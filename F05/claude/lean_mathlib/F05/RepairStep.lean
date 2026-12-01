import F05.RepairChain

/-!
# One chain move lowers `D` by `2e` at `ℓ¹` cost at most `4eℒ(G)`
-/

open Finset

namespace F05.Repair

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

lemma exists_hi (y : ℕ → ℝ) (q : Table ι N) (a : ι) (h : ∃ j, 0 < q a j) :
    ∃ H : Fin N, 0 < q a H ∧ ∀ j, 0 < q a j → y j ≤ y H := by
  classical
  obtain ⟨j0, hj0⟩ := h
  obtain ⟨H, hH, hmax⟩ := Finset.exists_max_image (univ.filter fun j => 0 < q a j)
    (fun j : Fin N => y j) ⟨j0, by simp [hj0]⟩
  exact ⟨H, (Finset.mem_filter.mp hH).2, fun j hj => hmax j (by simp [hj])⟩

lemma exists_lo (y : ℕ → ℝ) (q : Table ι N) (a : ι) (h : ∃ j, 0 < q a j) :
    ∃ L : Fin N, 0 < q a L ∧ ∀ j, 0 < q a j → y L ≤ y j := by
  classical
  obtain ⟨j0, hj0⟩ := h
  obtain ⟨L, hL, hmin⟩ := Finset.exists_min_image (univ.filter fun j => 0 < q a j)
    (fun j : Fin N => y j) ⟨j0, by simp [hj0]⟩
  exact ⟨L, (Finset.mem_filter.mp hL).2, fun j hj => hmin j (by simp [hj])⟩

lemma pos_lower_bound (q : Table ι N) : ∃ δ > 0, ∀ i j, 0 < q i j → δ ≤ q i j := by
  classical
  by_cases hne : (univ.filter (fun x : ι × Fin N => 0 < q x.1 x.2)).Nonempty
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _ (fun x : ι × Fin N => q x.1 x.2) hne
    exact ⟨q x.1 x.2, (Finset.mem_filter.mp hx).2, fun i j hij => hmin ⟨i, j⟩ (by simp [hij])⟩
  · exact ⟨1, one_pos, fun i j hij => absurd ⟨(i, j), by simp [hij]⟩ hne⟩

/-- Donor highs strictly increase along a shortest chain, so the transfer intervals
cover distinct grid gaps: `∑ 1/(h_n - l_{n+1}) ≤ ℒ(G)`. -/
lemma sum_inv_gap_le {y : ℕ → ℝ} (hy : StrictMono y) (k : ℕ) (H Lo : ℕ → Fin N)
    (hgap : ∀ n < k, y (Lo n) < y (H n)) (hinc : ∀ n, n + 1 < k → (H n : ℕ) < H (n+1)) :
    ∑ n ∈ range k, 1 / (y (H n) - y (Lo n)) ≤ gridCost y N := by
  have mono : ∀ m, m < k → ∀ n < m, (H n : ℕ) < H m := by
    intro m
    induction m with
    | zero => intro _ n hn; omega
    | succ m ih =>
      intro hm n hn
      have h1 := hinc m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | h
      · exact (ih (by omega) n h).trans h1
      · subst h; exact h1
  have hLoH : ∀ n < k, (Lo n : ℕ) < H n := fun n hn => hy.lt_iff_lt.mp (hgap n hn)
  have step1 : ∀ n ∈ range k,
      1 / (y (H n) - y (Lo n)) ≤ 1 / (y (H n) - y ((H n : ℕ) - 1)) := by
    intro n hn
    rw [mem_range] at hn
    have h1 := hLoH n hn
    have h2 : y ((H n : ℕ) - 1) < y (H n) := hy (by omega)
    have h3 : y (Lo n) ≤ y ((H n : ℕ) - 1) := hy.monotone (by omega)
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have inj : Set.InjOn (fun n => (H n : ℕ)) (range k : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    simp only at hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := mono b hb a h; omega
    · have := mono a ha b h; omega
  calc ∑ n ∈ range k, 1 / (y (H n) - y (Lo n))
      ≤ ∑ n ∈ range k, 1 / (y (H n) - y ((H n : ℕ) - 1)) := sum_le_sum step1
    _ = ∑ v ∈ (range k).image (fun n => (H n : ℕ)), 1 / (y v - y (v - 1)) :=
        (sum_image (f := fun v => 1 / (y v - y (v - 1))) inj).symm
    _ ≤ gridCost y N := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro v hv
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hv
          rw [mem_range] at hn
          have := hLoH n hn
          rw [mem_Ico]; exact ⟨by omega, (H n).isLt⟩
        · intro v hv _
          rw [mem_Ico] at hv
          have : y (v - 1) < y v := hy (by omega)
          have : 0 < y v - y (v-1) := by linarith
          positivity

/-- Support version: if all `H n`, `Lo n` lie in `U`, the cost is at most `ℒ(U)`. -/
lemma sum_inv_gap_le_on {y : ℕ → ℝ} (hy : StrictMono y) (U : Finset (Fin N)) (k : ℕ)
    (H Lo : ℕ → Fin N) (hU : ∀ n < k, H n ∈ U ∧ Lo n ∈ U)
    (hgap : ∀ n < k, y (Lo n) < y (H n)) (hinc : ∀ n, n + 1 < k → (H n : ℕ) < H (n+1)) :
    ∑ n ∈ range k, 1 / (y (H n) - y (Lo n)) ≤ supCost y U := by
  have mono : ∀ m, m < k → ∀ n < m, (H n : ℕ) < H m := by
    intro m
    induction m with
    | zero => intro _ n hn; omega
    | succ m ih =>
      intro hm n hn
      have h1 := hinc m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | h
      · exact (ih (by omega) n h).trans h1
      · subst h; exact h1
  have hLoH : ∀ n < k, Lo n < H n := fun n hn => Fin.lt_def.mpr (hy.lt_iff_lt.mp (hgap n hn))
  have step1 : ∀ n ∈ range k, 1 / (y (H n) - y (Lo n)) ≤ gapInv y U (H n) := by
    intro n hn
    rw [mem_range] at hn
    have hmem : Lo n ∈ U.filter (· < H n) := Finset.mem_filter.mpr ⟨(hU n hn).2, hLoH n hn⟩
    have hne : (U.filter (· < H n)).Nonempty := ⟨_, hmem⟩
    unfold gapInv
    rw [dif_pos hne]
    have h1 : Lo n ≤ (U.filter (· < H n)).max' hne := Finset.le_max' _ _ hmem
    have h2 := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    have h3 : y (Lo n) ≤ y ((U.filter (· < H n)).max' hne) := hy.monotone (Fin.le_def.mp h1)
    have h4 : y ((U.filter (· < H n)).max' hne) < y (H n) := hy (Fin.lt_def.mp h2)
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have inj : Set.InjOn H (range k : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := mono b hb a h; rw [hab] at this; omega
    · have := mono a ha b h; rw [hab] at this; omega
  calc ∑ n ∈ range k, 1 / (y (H n) - y (Lo n))
      ≤ ∑ n ∈ range k, gapInv y U (H n) := sum_le_sum step1
    _ = ∑ v ∈ (range k).image H, gapInv y U v := (sum_image (f := gapInv y U) inj).symm
    _ ≤ supCost y U := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro v hv
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hv
          exact (hU n (mem_range.mp hn)).1
        · intro v _ _
          exact gapInv_nonneg hy U v

/-- **Chain move.** If `D(q) > 0` then some admissible `q'` has `D(q') = D(q) - 2e` and
`‖q - q'‖₁ ≤ 4 e ℒ(G)`, for some `e > 0`. -/
theorem chain_step {y : ℕ → ℝ} (hy : StrictMono y) {s w : ι → ℝ} {ν : Fin N → ℝ}
    {q f : Table ι N} (hq : Admissible w ν q) (hf : Feasible y s w ν f)
    (hD : 0 < totDefect y s q) :
    ∃ e > 0, ∃ q' : Table ι N, Admissible w ν q' ∧
      totDefect y s q' = totDefect y s q - 2 * e ∧ l1 q q' ≤ 4 * e * suppCost y ν := by
  classical
  have hpos : ∃ i, 0 < defect y s q i := by
    by_contra h
    push_neg at h
    have hsum := sum_defect_zero hq hf
    have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => h i)).mp hsum
    have : totDefect y s q = 0 := by simp [totDefect, hz]
    linarith
  obtain ⟨k, g, hg, hneg, hshort⟩ := exists_short_chain hq hf hpos
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; linarith [hg.1]
    · exact h
  obtain ⟨j0, _, _, _, _⟩ := hg.2 0 hk
  have hHex : ∀ n, ∃ H : Fin N, n < k → (0 < q (g n) H ∧ ∀ j, 0 < q (g n) j → y j ≤ y H) := by
    intro n
    by_cases hn : n < k
    · obtain ⟨j, _, hj, _, _⟩ := hg.2 n hn
      obtain ⟨H, hH⟩ := exists_hi y q (g n) ⟨j, hj⟩
      exact ⟨H, fun _ => hH⟩
    · exact ⟨j0, fun h => absurd h hn⟩
  choose H hH using hHex
  have hLex : ∀ n, ∃ L : Fin N,
      n < k → (0 < q (g (n+1)) L ∧ ∀ j, 0 < q (g (n+1)) j → y L ≤ y j) := by
    intro n
    by_cases hn : n < k
    · obtain ⟨_, j', _, hj', _⟩ := hg.2 n hn
      obtain ⟨L, hL⟩ := exists_lo y q (g (n+1)) ⟨j', hj'⟩
      exact ⟨L, fun _ => hL⟩
    · exact ⟨j0, fun h => absurd h hn⟩
  choose Lo hLo using hLex
  have hgap : ∀ n < k, y (Lo n) < y (H n) := by
    intro n hn
    obtain ⟨j, j', hj, hj', hlt⟩ := hg.2 n hn
    linarith [(hH n hn).2 j hj, (hLo n hn).2 j' hj']
  have hinc : ∀ n, n + 1 < k → (H n : ℕ) < H (n+1) := by
    intro n hn
    have hno := hshort n (by omega)
    have h1 : y (H n) ≤ y (Lo (n+1)) := by
      by_contra hlt
      push_neg at hlt
      exact hno ⟨H n, Lo (n+1), (hH n (by omega)).1, (hLo (n+1) hn).1, hlt⟩
    have h2 := hgap (n+1) hn
    exact hy.lt_iff_lt.mp (by linarith)
  have hocc : ∀ i j, 0 < q i j → j ∈ univ.filter (fun j => 0 < ν j) := by
    intro i j h
    rw [Finset.mem_filter, ← hq.col j]
    refine ⟨mem_univ _, lt_of_lt_of_le h ?_⟩
    exact Finset.single_le_sum (f := fun i => q i j) (fun i _ => hq.nonneg i j) (mem_univ i)
  have hsumle := sum_inv_gap_le_on hy _ k H Lo
    (fun n hn => ⟨hocc _ _ (hH n hn).1, hocc _ _ (hLo n hn).1⟩) hgap hinc
  set C := ∑ n ∈ range k, 1 / (y (H n) - y (Lo n)) with hC
  have hgpos : ∀ n ∈ range k, 0 < y (H n) - y (Lo n) := fun n hn => by
    have := hgap n (mem_range.mp hn); linarith
  have hC0 : 0 ≤ C := sum_nonneg fun n hn => by have := hgpos n hn; positivity
  obtain ⟨δ, hδ, hδq⟩ := pos_lower_bound q
  set d0 := defect y s q (g 0) with hd0
  set dk := defect y s q (g k) with hdk
  set e := min d0 (min (-dk) (δ / (2 * C + 1))) with he
  have he0 : 0 < e := lt_min hg.1 (lt_min (by linarith) (by positivity))
  have hed0 : e ≤ d0 := min_le_left _ _
  have hedk : e ≤ -dk := (min_le_right _ _).trans (min_le_left _ _)
  have heδ : e ≤ δ / (2 * C + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have h2eC : 2 * e * C ≤ δ := by
    have : e * (2 * C + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp heδ
    nlinarith
  set m : ℕ → ℝ := fun n => e / (y (H n) - y (Lo n)) with hm
  have hm0 : ∀ n ∈ range k, 0 ≤ m n := fun n hn => by
    have := hgpos n hn; simp only [m]; positivity
  have hmgap : ∀ n ∈ range k, m n * (y (H n) - y (Lo n)) = e := by
    intro n hn
    have := (hgpos n hn).ne'
    simp only [m]; field_simp
  have hmsum : ∑ n ∈ range k, m n = e * C := by
    simp only [m, hC, Finset.mul_sum]
    apply sum_congr rfl; intro n _; ring
  set Δ : ℕ → Table ι N := fun n => exch (g n) (g (n+1)) (H n) (Lo n) (m n) with hΔ
  set q' : Table ι N := fun i j => q i j + ∑ n ∈ range k, Δ n i j with hq'
  have hrow' : ∀ i, rowTot q' i = rowTot q i := by
    intro i
    have : ∑ j, ∑ n ∈ range k, Δ n i j = 0 := by
      rw [Finset.sum_comm]; simp [Δ, exch_row]
    simp only [rowTot, q', Finset.sum_add_distrib, this, add_zero]
  have hcol' : ∀ j, colTot q' j = colTot q j := by
    intro j
    have : ∑ i, ∑ n ∈ range k, Δ n i j = 0 := by
      rw [Finset.sum_comm]; simp [Δ, exch_col]
    simp only [colTot, q', Finset.sum_add_distrib, this, add_zero]
  have hmom : ∀ i, moment y q' i =
      moment y q i + ((if i = g k then e else 0) - (if i = g 0 then e else 0)) := by
    intro i
    simp only [moment, q', add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (s := univ)]
    congr 1
    have : ∀ n ∈ range k, ∑ j, Δ n i j * y j =
        (if i = g (n+1) then e else 0) - (if i = g n then e else 0) := by
      intro n hn
      simp only [Δ]
      rw [exch_mom, hmgap n hn]
    rw [Finset.sum_congr rfl this]
    exact Finset.sum_range_sub (fun n => if i = g n then e else 0) k
  have hdef : ∀ i, defect y s q' i =
      defect y s q i + ((if i = g k then e else 0) - (if i = g 0 then e else 0)) := by
    intro i
    rw [defect_eq, defect_eq, hmom, hrow']; ring
  have hne : g 0 ≠ g k := by
    intro h; have := hg.1; rw [h] at this; linarith
  refine ⟨e, he0, q', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- nonnegativity
    intro i j
    by_cases hz : q i j = 0
    · have : 0 ≤ ∑ n ∈ range k, Δ n i j := by
        apply sum_nonneg
        intro n hn
        have hnk := mem_range.mp hn
        apply exch_nonneg_off _ _ _ _ (hm0 n hn)
        · rintro ⟨rfl, rfl⟩; linarith [(hH n hnk).1]
        · rintro ⟨rfl, rfl⟩; linarith [(hLo n hnk).1]
      simp only [q', hz, zero_add]; exact this
    · have hqpos : 0 < q i j := lt_of_le_of_ne (hq.nonneg i j) (Ne.symm hz)
      have hlow : -(2 * e * C) ≤ ∑ n ∈ range k, Δ n i j := by
        calc -(2 * e * C) = ∑ n ∈ range k, -(2 * m n) := by
              rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hmsum]; ring
          _ ≤ _ := sum_le_sum fun n hn => exch_lower _ _ _ _ (hm0 n hn) i j
      have := hδq i j hqpos
      simp only [q']; linarith
  · intro i; rw [hrow', hq.row]
  · intro j; rw [hcol', hq.col]
  · -- the total defect drops by exactly 2e
    have hdiff : ∑ i, (|defect y s q' i| - |defect y s q i|) = -(2 * e) := by
      rw [Finset.sum_eq_add (g 0) (g k) hne]
      · have e0 : defect y s q' (g 0) = defect y s q (g 0) - e := by
          rw [hdef]; simp [hne]; ring
        have ek : defect y s q' (g k) = defect y s q (g k) + e := by
          rw [hdef]; simp [hne.symm]
        rw [e0, ek, abs_of_nonneg (by linarith : (0:ℝ) ≤ defect y s q (g 0) - e),
          abs_of_pos hg.1, abs_of_nonpos (by linarith : defect y s q (g k) + e ≤ 0),
          abs_of_neg hneg]
        ring
      · intro c _ hc
        rw [hdef]; simp [hc.1, hc.2]
      · intro h; exact absurd (mem_univ _) h
      · intro h; exact absurd (mem_univ _) h
    have : totDefect y s q' = totDefect y s q + ∑ i, (|defect y s q' i| - |defect y s q i|) := by
      simp only [totDefect, Finset.sum_sub_distrib]; ring
    rw [this, hdiff]; ring
  · -- cost
    have hcell : ∀ i j, |q i j - q' i j| ≤ ∑ n ∈ range k, |Δ n i j| := by
      intro i j
      simp only [q']
      rw [show q i j - (q i j + ∑ n ∈ range k, Δ n i j) = -∑ n ∈ range k, Δ n i j by ring,
        abs_neg]
      exact Finset.abs_sum_le_sum_abs _ _
    calc l1 q q' ≤ ∑ i, ∑ j, ∑ n ∈ range k, |Δ n i j| :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => hcell i j
      _ = ∑ i, ∑ n ∈ range k, ∑ j, |Δ n i j| := by
          congr 1; ext i; exact Finset.sum_comm
      _ = ∑ n ∈ range k, ∑ i, ∑ j, |Δ n i j| := Finset.sum_comm
      _ ≤ ∑ n ∈ range k, 4 * m n := sum_le_sum fun n hn => exch_abs _ _ _ _ (hm0 n hn)
      _ = 4 * (e * C) := by rw [← Finset.mul_sum, hmsum]
      _ ≤ 4 * e * suppCost y ν := by unfold suppCost; nlinarith

end F05.Repair
