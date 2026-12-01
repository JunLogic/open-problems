import F05.RepairDefs

/-!
# Exchange chains (Lemma "Exchange chain")
-/

open Finset

namespace F05.Repair

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- `a → b` when some occupied price of `a` lies strictly above some occupied price of `b`. -/
def Edge (y : ℕ → ℝ) (q : Table ι N) (a b : ι) : Prop :=
  ∃ j j' : Fin N, 0 < q a j ∧ 0 < q b j' ∧ y j' < y j

/-- A lowest block of column mass has the least moment among sub-tables with the same mass. -/
lemma lowest_block (y : ℕ → ℝ) {q f : Table ι N} (hq : ∀ i j, 0 ≤ q i j) (hf : ∀ i j, 0 ≤ f i j)
    (hcol : ∀ j, colTot q j = colTot f j) (A : Finset ι)
    (hrow : ∑ i ∈ A, rowTot q i = ∑ i ∈ A, rowTot f i) (τ : ℝ)
    (h1 : ∀ a ∈ A, ∀ j, 0 < q a j → y j ≤ τ) (h2 : ∀ b ∉ A, ∀ j, 0 < q b j → τ ≤ y j) :
    ∑ i ∈ A, moment y q i ≤ ∑ i ∈ A, moment y f i := by
  set P : Fin N → ℝ := fun j => ∑ i ∈ A, q i j
  set F : Fin N → ℝ := fun j => ∑ i ∈ A, f i j
  have hP : ∑ i ∈ A, moment y q i = ∑ j, P j * y j := by
    simp only [moment, P, Finset.sum_mul]; exact Finset.sum_comm
  have hF : ∑ i ∈ A, moment y f i = ∑ j, F j * y j := by
    simp only [moment, F, Finset.sum_mul]; exact Finset.sum_comm
  have hmass : ∑ j, P j = ∑ j, F j := by
    simp only [P, F]; rw [Finset.sum_comm, Finset.sum_comm (s := univ)]
    simpa [rowTot] using hrow
  have key : ∀ j, 0 ≤ (F j - P j) * (y j - τ) := by
    intro j
    rcases lt_trichotomy (y j) τ with hlt | heq | hgt
    · -- below τ: the block holds all of column j
      have hPc : P j = colTot q j := by
        rw [colTot, ← Finset.sum_add_sum_compl A]
        have : ∑ i ∈ Aᶜ, q i j = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rcases (hq i j).lt_or_eq with h | h
          · exact absurd (h2 i (Finset.mem_compl.mp hi) j h) (not_le.mpr hlt)
          · exact h.symm
        simp [P, this]
      have hFc : F j ≤ colTot f j := by
        rw [colTot, ← Finset.sum_add_sum_compl A]
        have : 0 ≤ ∑ i ∈ Aᶜ, f i j := Finset.sum_nonneg fun i _ => hf i j
        simp only [F]; linarith
      have : F j - P j ≤ 0 := by rw [hPc, hcol]; linarith
      exact mul_nonneg_of_nonpos_of_nonpos this (by linarith)
    · simp [heq]
    · have hP0 : P j = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        rcases (hq a j).lt_or_eq with h | h
        · exact absurd (h1 a ha j h) (not_le.mpr hgt)
        · exact h.symm
      have : 0 ≤ F j := Finset.sum_nonneg fun i _ => hf i j
      rw [hP0]; exact mul_nonneg (by linarith) (by linarith)
  have hsum : 0 ≤ ∑ j, (F j - P j) * (y j - τ) := Finset.sum_nonneg fun j _ => key j
  have expand : ∑ j, (F j - P j) * (y j - τ) =
      (∑ j, F j * y j - ∑ j, P j * y j) - τ * (∑ j, F j - ∑ j, P j) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; ext j; ring
  rw [hP, hF]
  rw [expand, hmass] at hsum
  linarith

lemma exists_tau (y : ℕ → ℝ) (q : Table ι N) (A : Finset ι)
    (sep : ∀ a ∈ A, ∀ b ∉ A, ∀ j j', 0 < q a j → 0 < q b j' → y j ≤ y j') :
    ∃ τ, (∀ a ∈ A, ∀ j, 0 < q a j → y j ≤ τ) ∧ (∀ b ∉ A, ∀ j, 0 < q b j → τ ≤ y j) := by
  classical
  by_cases hne : ((A ×ˢ (univ : Finset (Fin N))).filter (fun x => 0 < q x.1 x.2)).Nonempty
  · obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image _ (fun x : ι × Fin N => y x.2) hne
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hx
    refine ⟨y x.2, ?_, ?_⟩
    · intro a ha j hj
      exact hmax ⟨a, j⟩ (by simp [ha, hj])
    · intro b hb j hj
      exact sep x.1 hx.1 b hb x.2 j hx.2 hj
  · refine ⟨-(∑ j : Fin N, |y j|), ?_, ?_⟩
    · intro a ha j hj
      exact absurd ⟨(a, j), by simp [ha, hj]⟩ hne
    · intro b _ j _
      have := Finset.single_le_sum (f := fun j : Fin N => |y j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
      have := neg_abs_le (y j)
      linarith

/-- A chain of length `k`: starts at a row of positive defect, consecutive rows joined by edges. -/
def IsChain (y : ℕ → ℝ) (s : ι → ℝ) (q : Table ι N) (k : ℕ) (g : ℕ → ι) : Prop :=
  0 < defect y s q (g 0) ∧ ∀ n < k, Edge y q (g n) (g (n+1))

/-- Some row of negative defect is reachable from the positive rows. -/
lemma exists_chain {y : ℕ → ℝ} {s w : ι → ℝ} {ν : Fin N → ℝ} {q f : Table ι N}
    (hq : Admissible w ν q) (hf : Feasible y s w ν f) (hpos : ∃ i, 0 < defect y s q i) :
    ∃ k g, IsChain y s q k g ∧ defect y s q (g k) < 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  set A : Finset ι := univ.filter (fun i => ∃ k g, IsChain y s q k g ∧ g k = i) with hA
  have memA : ∀ i, i ∈ A ↔ ∃ k g, IsChain y s q k g ∧ g k = i := by simp [A]
  have nonnegA : ∀ i ∈ A, 0 ≤ defect y s q i := by
    intro i hi
    obtain ⟨k, g, hg, rfl⟩ := (memA i).1 hi
    exact hcon k g hg
  have sep : ∀ a ∈ A, ∀ b ∉ A, ∀ j j', 0 < q a j → 0 < q b j' → y j ≤ y j' := by
    intro a ha b hb j j' hj hj'
    by_contra hlt
    push_neg at hlt
    apply hb
    obtain ⟨k, g, hg, rfl⟩ := (memA _).1 ha
    refine (memA b).2 ⟨k+1, fun n => if n ≤ k then g n else b, ⟨by simpa using hg.1, ?_⟩, by simp⟩
    intro n hn
    by_cases hnk : n < k
    · have e1 : n ≤ k := hnk.le
      have e2 : n + 1 ≤ k := hnk
      simp only [e1, e2, ite_true]
      exact hg.2 n hnk
    · have : n = k := by omega
      subst this
      simp only [le_refl, ite_true, show ¬ (n + 1 ≤ n) by omega, ite_false]
      exact ⟨j, j', hj, hj', hlt⟩
  obtain ⟨τ, h1, h2⟩ := exists_tau y q A sep
  have hrowA : ∑ i ∈ A, rowTot q i = ∑ i ∈ A, rowTot f i := by
    simp [hq.row, hf.row]
  have hcolq : ∀ j, colTot q j = colTot f j := fun j => by rw [hq.col, hf.col]
  have hmom := lowest_block y hq.nonneg hf.nonneg hcolq A hrowA τ h1 h2
  have hle : ∑ i ∈ A, defect y s q i ≤ 0 := by
    have e1 : ∑ i ∈ A, defect y s q i = ∑ i ∈ A, moment y q i - ∑ i ∈ A, s i * w i := by
      simp [defect_eq, hq.row, Finset.sum_sub_distrib]
    have e2 : ∑ i ∈ A, defect y s f i = ∑ i ∈ A, moment y f i - ∑ i ∈ A, s i * w i := by
      simp [defect_eq, hf.row, Finset.sum_sub_distrib]
    have e3 : ∑ i ∈ A, defect y s f i = 0 := by simp [hf.mart]
    linarith
  obtain ⟨i0, hi0⟩ := hpos
  have hi0A : i0 ∈ A := (memA i0).2 ⟨0, fun _ => i0, ⟨hi0, fun n hn => absurd hn (Nat.not_lt_zero _)⟩, rfl⟩
  have : 0 < ∑ i ∈ A, defect y s q i := Finset.sum_pos' nonnegA ⟨i0, hi0A, hi0⟩
  linarith

/-- A shortest chain has no shortcuts two steps ahead. -/
lemma exists_short_chain {y : ℕ → ℝ} {s w : ι → ℝ} {ν : Fin N → ℝ} {q f : Table ι N}
    (hq : Admissible w ν q) (hf : Feasible y s w ν f) (hpos : ∃ i, 0 < defect y s q i) :
    ∃ k g, IsChain y s q k g ∧ defect y s q (g k) < 0 ∧
      ∀ n, n + 2 ≤ k → ¬ Edge y q (g n) (g (n+2)) := by
  classical
  have h := exists_chain hq hf hpos
  obtain ⟨g, hg, hneg⟩ := Nat.find_spec h
  refine ⟨Nat.find h, g, hg, hneg, ?_⟩
  intro n hn hE
  set k := Nat.find h with hk
  have hshort : ∃ g', IsChain y s q (k - 1) g' ∧ defect y s q (g' (k - 1)) < 0 := by
    refine ⟨fun v => if v ≤ n then g v else g (v+1), ⟨?_, ?_⟩, ?_⟩
    · simpa using hg.1
    · intro v hv
      rcases lt_trichotomy v n with hvn | hvn | hvn
      · have e1 : v ≤ n := hvn.le
        have e2 : v + 1 ≤ n := hvn
        simp only [e1, e2, ite_true]
        exact hg.2 v (by omega)
      · subst hvn
        simp only [le_refl, ite_true, show ¬ (v + 1 ≤ v) by omega, ite_false]
        exact hE
      · have e1 : ¬ v ≤ n := by omega
        have e2 : ¬ v + 1 ≤ n := by omega
        simp only [e1, e2, ite_false]
        exact hg.2 (v+1) (by omega)
    · have e1 : ¬ k - 1 ≤ n := by omega
      have e2 : k - 1 + 1 = k := by omega
      simp only [e1, ite_false, e2]
      exact hneg
  exact Nat.find_min h (by omega : k - 1 < k) hshort

end F05.Repair
