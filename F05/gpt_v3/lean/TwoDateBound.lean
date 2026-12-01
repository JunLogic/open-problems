import F05.RepairStep
import F05.TwoDateBinary

/-! The signed exchange-chain estimate and compactness repair for a two-date Asian call. -/

open Finset

namespace F05.Repair

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

private def callSecant (K x a b : ℝ) : ℝ :=
  (twoDateCall K x b - twoDateCall K x a) / (b - a)

private lemma callSecant_bounds (K x : ℝ) {a b : ℝ} (hab : a < b) :
    0 ≤ callSecant K x a b ∧ callSecant K x a b ≤ 1 / 2 := by
  unfold callSecant twoDateCall
  have hgap : 0 < b - a := sub_pos.mpr hab
  constructor
  · apply div_nonneg _ hgap.le
    exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  · apply (div_le_iff₀ hgap).mpr
    simp only [max_def]
    split_ifs <;> linarith

/-- On ordered, disjoint price intervals, the call secants are ordered if the rows are ordered.
If the lower interval has positive payoff at its right endpoint, the upper interval is entirely
in the affine region of slope 1/2. Otherwise the lower interval has slope zero. -/
private lemma callSecant_le (K : ℝ) {x x' a b a' b' : ℝ} (hx : x ≤ x')
    (hab : a < b) (hba' : b ≤ a') (ha'b' : a' < b') :
    callSecant K x a b ≤ callSecant K x' a' b' := by
  by_cases h : (x + b) / 2 - K ≤ 0
  · have ha : (x + a) / 2 - K ≤ 0 := by linarith
    have hzero : callSecant K x a b = 0 := by
      simp [callSecant, twoDateCall, max_eq_right h, max_eq_right ha]
    rw [hzero]
    exact (callSecant_bounds K x' ha'b').1
  · have ha' : 0 ≤ (x' + a') / 2 - K := by linarith
    have hb' : 0 ≤ (x' + b') / 2 - K := by linarith
    have hhalf : callSecant K x' a' b' = 1 / 2 := by
      unfold callSecant twoDateCall
      rw [max_eq_left ha', max_eq_left hb', div_eq_iff (sub_ne_zero.mpr ha'b'.ne')]
      ring
    rw [hhalf]
    exact (callSecant_bounds K x hab).2

/-- The signed sum in the ordered-chain lemma, directly on secants of the call. -/
private lemma callSecant_chain_loss (K : ℝ) (x a b : ℕ → ℝ) (k : ℕ)
    (hgap : ∀ n < k, a n < b n)
    (hinterval : ∀ n, n + 1 < k → b n ≤ a (n + 1))
    (hprice : ∀ n, n + 1 < k → x n ≤ x (n + 2)) :
    ∑ n ∈ range k,
      (callSecant K (x n) (a n) (b n) - callSecant K (x (n + 1)) (a n) (b n)) ≤ 1 / 2 := by
  have hprefix : ∀ n < k, ∑ t ∈ range (n + 1),
      (callSecant K (x t) (a t) (b t) - callSecant K (x (t + 1)) (a t) (b t)) ≤
        callSecant K (x n) (a n) (b n) := by
    intro n
    induction n with
    | zero =>
      intro hn
      simpa using sub_le_self (callSecant K (x 0) (a 0) (b 0))
        (callSecant_bounds K (x 1) (hgap 0 hn)).1
    | succ n ih =>
      intro hn
      rw [sum_range_succ]
      have hcompare := callSecant_le K (hprice n hn) (hgap n (by omega))
        (hinterval n hn) (hgap (n + 1) hn)
      have hprev := ih (by omega)
      linarith
  cases k with
  | zero => norm_num
  | succ n =>
    exact (hprefix n (Nat.lt_succ_self _)).trans (callSecant_bounds K _ (hgap n (by omega))).2

/-- Trim the exchange chain to a shortest contiguous segment with defects of opposite signs.
The absence of two-step shortcuts is inherited by this segment. -/
private lemma exists_price_chain {y : ℕ → ℝ} {s w : ι → ℝ} {ν : Fin N → ℝ}
    {q f : Table ι N} (hq : Admissible w ν q) (hf : Feasible y s w ν f)
    (hpos : ∃ i, 0 < defect y s q i) :
    ∃ k g, IsChain y s q k g ∧ defect y s q (g k) < 0 ∧
      (∀ n, 0 < n → n < k → defect y s q (g n) = 0) ∧
      (∀ n, n + 2 ≤ k → ¬ Edge y q (g n) (g (n + 2))) := by
  classical
  obtain ⟨m, g, hg, hneg, hshort⟩ := exists_short_chain hq hf hpos
  have hsegment : ∃ k, ∃ a, a + k ≤ m ∧ 0 < defect y s q (g a) ∧
      defect y s q (g (a + k)) < 0 :=
    ⟨m, 0, by simp, by simpa using hg.1, by simpa using hneg⟩
  set k := Nat.find hsegment
  obtain ⟨a, ham, ha, hak⟩ := Nat.find_spec hsegment
  change a + k ≤ m at ham
  change defect y s q (g (a + k)) < 0 at hak
  refine ⟨k, fun n => g (a + n), ⟨by simpa using ha, ?_⟩, hak, ?_, ?_⟩
  · intro n hn
    exact hg.2 (a + n) (by omega)
  · intro n hn hnk
    rcases lt_trichotomy (defect y s q (g (a + n))) 0 with hneg' | heq | hpos'
    · exact False.elim (Nat.find_min hsegment hnk ⟨a, by omega, ha, hneg'⟩)
    · exact heq
    · have hkn : a + n + (k - n) = a + k := by omega
      exact False.elim (Nat.find_min hsegment (show k - n < k by omega)
        ⟨a + n, by omega, hpos', hkn ▸ hak⟩)
  · intro n hn
    simpa only [Nat.add_assoc] using hshort (a + n) (by omega)

omit [Fintype ι] [DecidableEq ι] in
private lemma source_le_of_nonneg_defect {y : ℕ → ℝ} {s : ι → ℝ} {q : Table ι N}
    (hq : ∀ i j, 0 ≤ q i j) (i : ι) {b : ℝ}
    (hi : ∃ j, 0 < q i j) (hb : ∀ j, 0 < q i j → y j ≤ b)
    (hd : 0 ≤ defect y s q i) : s i ≤ b := by
  by_contra! h
  obtain ⟨j, hj⟩ := hi
  have hsum : defect y s q i < 0 := by
    apply sum_neg'
    · intro j' _
      rcases (hq i j').eq_or_lt with hz | hp
      · simp [← hz]
      · exact mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith [hb j' hp])
    · exact ⟨j, mem_univ _, mul_neg_of_pos_of_neg hj (by linarith [hb j hj])⟩
  linarith

omit [Fintype ι] [DecidableEq ι] in
private lemma source_ge_of_nonpos_defect {y : ℕ → ℝ} {s : ι → ℝ} {q : Table ι N}
    (hq : ∀ i j, 0 ≤ q i j) (i : ι) {a : ℝ}
    (hi : ∃ j, 0 < q i j) (ha : ∀ j, 0 < q i j → a ≤ y j)
    (hd : defect y s q i ≤ 0) : a ≤ s i := by
  by_contra! h
  obtain ⟨j, hj⟩ := hi
  have hsum : 0 < defect y s q i := by
    apply sum_pos'
    · intro j' _
      rcases (hq i j').eq_or_lt with hz | hp
      · simp [← hz]
      · exact mul_nonneg hp.le (by linarith [ha j' hp])
    · exact ⟨j, mem_univ _, mul_pos hj (by linarith [ha j hj])⟩
  linarith

private lemma bump_payoff (Φ : ι → Fin N → ℝ) (a : ι) (j : Fin N) (c : ℝ) :
    ∑ i, ∑ l, bump a j c i l * Φ i l = c * Φ a j := by
  simp [bump, ite_and, Finset.sum_ite_eq']

private lemma exch_payoff (Φ : ι → Fin N → ℝ) (a b : ι) (h l : Fin N) (c : ℝ) :
    ∑ i, ∑ j, exch a b h l c i j * Φ i j =
      -(c * ((Φ a h - Φ a l) - (Φ b h - Φ b l))) := by
  simp only [exch, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, bump_payoff]
  ring

/-- One move lowers the defect by 2e and loses at most e/2 in signed call price. -/
private lemma two_date_chain_step {y : ℕ → ℝ} {s w : ι → ℝ} {ν : Fin N → ℝ}
    {q f : Table ι N} (hq : Admissible w ν q) (hf : Feasible y s w ν f)
    (K : ℝ) (hD : 0 < totDefect y s q) :
    ∃ e > 0, ∃ q' : Table ι N, Admissible w ν q' ∧
      totDefect y s q' = totDefect y s q - 2 * e ∧
      twoDatePrice y s K q - twoDatePrice y s K q' ≤ e / 2 := by
  classical
  have hpos : ∃ i, 0 < defect y s q i := by
    by_contra! h
    have hz := (sum_eq_zero_iff_of_nonpos (fun i (_ : i ∈ univ) => h i)).mp
      (sum_defect_zero hq hf)
    have : totDefect y s q = 0 := by simp [totDefect, hz]
    linarith
  obtain ⟨k, g, hg, hneg, hinterior, hshort⟩ := exists_price_chain hq hf hpos
  have hk : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    rw [this] at hneg
    linarith [hg.1]
  obtain ⟨j0, _, _, _, _⟩ := hg.2 0 hk
  have hHex : ∀ n, ∃ H : Fin N, n < k →
      0 < q (g n) H ∧ ∀ j, 0 < q (g n) j → y j ≤ y H := by
    intro n
    by_cases hn : n < k
    · obtain ⟨j, _, hj, _, _⟩ := hg.2 n hn
      obtain ⟨H, hH⟩ := exists_hi y q (g n) ⟨j, hj⟩
      exact ⟨H, fun _ => hH⟩
    · exact ⟨j0, fun h => absurd h hn⟩
  have hLex : ∀ n, ∃ Lo : Fin N, n < k →
      0 < q (g (n + 1)) Lo ∧ ∀ j, 0 < q (g (n + 1)) j → y Lo ≤ y j := by
    intro n
    by_cases hn : n < k
    · obtain ⟨_, j, _, hj, _⟩ := hg.2 n hn
      obtain ⟨Lo, hLo⟩ := exists_lo y q (g (n + 1)) ⟨j, hj⟩
      exact ⟨Lo, fun _ => hLo⟩
    · exact ⟨j0, fun h => absurd h hn⟩
  choose H hH using hHex
  choose Lo hLo using hLex
  have hgap : ∀ n < k, y (Lo n) < y (H n) := by
    intro n hn
    obtain ⟨j, j', hj, hj', hlt⟩ := hg.2 n hn
    linarith [(hH n hn).2 j hj, (hLo n hn).2 j' hj']
  have hinterval : ∀ n, n + 1 < k → y (H n) ≤ y (Lo (n + 1)) := by
    intro n hn
    by_contra! hlt
    exact hshort n (by omega) ⟨_, _, (hH n (by omega)).1, (hLo (n + 1) hn).1, hlt⟩
  have hprice : ∀ n, n + 1 < k → s (g n) ≤ s (g (n + 2)) := by
    intro n hn
    have hd : 0 ≤ defect y s q (g n) := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact hg.1.le
      · exact (hinterior n h (by omega)).ge
    have hd' : defect y s q (g (n + 2)) ≤ 0 := by
      by_cases h : n + 2 = k
      · rw [h]; exact hneg.le
      · exact (hinterior (n + 2) (by omega) (by omega)).le
    exact (source_le_of_nonneg_defect hq.nonneg _ ⟨_, (hH n (by omega)).1⟩
      (hH n (by omega)).2 hd).trans ((hinterval n hn).trans
      (source_ge_of_nonpos_defect hq.nonneg _ ⟨_, (hLo (n + 1) hn).1⟩ (hLo (n + 1) hn).2 hd'))
  have hloss := callSecant_chain_loss K (s ∘ g) (fun n => y (Lo n)) (fun n => y (H n))
    k hgap hinterval hprice
  let gap := fun n => y (H n) - y (Lo n)
  have hgap_pos : ∀ n ∈ range k, 0 < gap n := fun n hn => sub_pos.mpr (hgap n (mem_range.mp hn))
  let C := ∑ n ∈ range k, 1 / gap n
  have hC : 0 ≤ C := sum_nonneg fun n hn => one_div_nonneg.mpr (hgap_pos n hn).le
  obtain ⟨δ, hδ, hδq⟩ := pos_lower_bound q
  let e := min (defect y s q (g 0)) (min (-defect y s q (g k)) (δ / (2 * C + 1)))
  have he : 0 < e := lt_min hg.1 (lt_min (neg_pos.mpr hneg) (by positivity))
  have hd0 : e ≤ defect y s q (g 0) := min_le_left _ _
  have hdk : e ≤ -defect y s q (g k) := (min_le_right _ _).trans (min_le_left _ _)
  have hbudget : 2 * e * C ≤ δ := by
    have heδ : e ≤ δ / (2 * C + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ (by positivity)).mp heδ
    nlinarith
  let mass := fun n => e / gap n
  have hmass : ∀ n ∈ range k, 0 ≤ mass n := fun n hn => div_nonneg he.le (hgap_pos n hn).le
  have htransfer : ∀ n ∈ range k, mass n * gap n = e := by
    intro n hn
    exact div_mul_cancel₀ _ (hgap_pos n hn).ne'
  have hmass_sum : ∑ n ∈ range k, mass n = e * C := by
    simp only [mass, C, mul_sum]
    apply sum_congr rfl
    intro n _
    ring
  let Δ := fun n => exch (g n) (g (n + 1)) (H n) (Lo n) (mass n)
  let q' : Table ι N := fun i j => q i j + ∑ n ∈ range k, Δ n i j
  have hrow' (i : ι) : rowTot q' i = rowTot q i := by
    have : ∑ j, ∑ n ∈ range k, Δ n i j = 0 := by
      rw [sum_comm]
      simp [Δ, exch_row]
    simp only [rowTot, q', sum_add_distrib, this, add_zero]
  have hcol' (j : Fin N) : colTot q' j = colTot q j := by
    have : ∑ i, ∑ n ∈ range k, Δ n i j = 0 := by
      rw [sum_comm]
      simp [Δ, exch_col]
    simp only [colTot, q', sum_add_distrib, this, add_zero]
  have hmom (i : ι) : moment y q' i =
      moment y q i + ((if i = g k then e else 0) - (if i = g 0 then e else 0)) := by
    simp only [moment, q', add_mul, sum_add_distrib, sum_mul]
    rw [sum_comm (s := univ)]
    congr 1
    have hedges (n : ℕ) (hn : n ∈ range k) : ∑ j, Δ n i j * y j =
        (if i = g (n + 1) then e else 0) - (if i = g n then e else 0) := by
      have heq : mass n * (y (H n) - y (Lo n)) = e := htransfer n hn
      simp only [Δ, exch_mom, heq]
    rw [sum_congr rfl hedges]
    exact sum_range_sub (fun n => if i = g n then e else 0) k
  have hdef (i : ι) : defect y s q' i =
      defect y s q i + ((if i = g k then e else 0) - (if i = g 0 then e else 0)) := by
    rw [defect_eq, defect_eq, hmom, hrow']
    ring
  have hne : g 0 ≠ g k := by
    intro h
    have hpos0 := hg.1
    rw [h] at hpos0
    linarith
  refine ⟨e, he, q', ⟨?_, fun i => (hrow' i).trans (hq.row i),
    fun j => (hcol' j).trans (hq.col j)⟩, ?_, ?_⟩
  · intro i j
    rcases (hq.nonneg i j).eq_or_lt with hz | hp
    · simp only [q', ← hz, zero_add]
      apply sum_nonneg
      intro n hn
      have hnk := mem_range.mp hn
      apply exch_nonneg_off _ _ _ _ (hmass n hn)
      · rintro ⟨rfl, rfl⟩
        linarith [(hH n hnk).1]
      · rintro ⟨rfl, rfl⟩
        linarith [(hLo n hnk).1]
    · have hlow : -(2 * e * C) ≤ ∑ n ∈ range k, Δ n i j := by
        calc
          -(2 * e * C) = ∑ n ∈ range k, -(2 * mass n) := by
            rw [sum_neg_distrib, ← mul_sum, hmass_sum]
            ring
          _ ≤ _ := sum_le_sum fun n hn => exch_lower _ _ _ _ (hmass n hn) i j
      have hδij := hδq i j hp
      simp only [q']
      linarith
  · have hdiff : ∑ i, (|defect y s q' i| - |defect y s q i|) = -(2 * e) := by
      rw [sum_eq_add (g 0) (g k) hne]
      · have e0 : defect y s q' (g 0) = defect y s q (g 0) - e := by
          rw [hdef]; simp [hne]; ring
        have ek : defect y s q' (g k) = defect y s q (g k) + e := by
          rw [hdef]; simp [hne.symm]
        rw [e0, ek, abs_of_nonneg (sub_nonneg.mpr hd0), abs_of_pos hg.1,
          abs_of_nonpos (by linarith : defect y s q (g k) + e ≤ 0), abs_of_neg hneg]
        ring
      · intro i _ hi
        simp [hdef, hi.1, hi.2]
      · simp
      · simp
    rw [sum_sub_distrib] at hdiff
    change totDefect y s q' - totDefect y s q = -(2 * e) at hdiff
    linarith
  · let Φ := fun (i : ι) (j : Fin N) => twoDateCall K (s i) (y j)
    let loss := fun n => callSecant K (s (g n)) (y (Lo n)) (y (H n)) -
      callSecant K (s (g (n + 1))) (y (Lo n)) (y (H n))
    have hsum : ∑ n ∈ range k, loss n ≤ 1 / 2 := hloss
    have heach (n : ℕ) (hn : n ∈ range k) : ∑ i, ∑ j, Δ n i j * Φ i j = -(e * loss n) := by
      simp only [Δ, exch_payoff, Φ, mass, loss, callSecant]
      change -((e / gap n) * _) = -(e * (_ / gap n - _ / gap n))
      rw [← sub_div, div_mul_eq_mul_div, mul_div_assoc]
    have hchange : twoDatePrice y s K q' = twoDatePrice y s K q -
        e * ∑ n ∈ range k, loss n := by
      have hreorder : ∑ i, ∑ j, ∑ n ∈ range k, Δ n i j * Φ i j =
          ∑ n ∈ range k, ∑ i, ∑ j, Δ n i j * Φ i j := by
        calc
          _ = ∑ i, ∑ n ∈ range k, ∑ j, Δ n i j * Φ i j := by
            apply sum_congr rfl
            intro i _
            exact sum_comm
          _ = _ := sum_comm
      change (∑ i, ∑ j, q' i j * Φ i j) = (∑ i, ∑ j, q i j * Φ i j) - _
      simp only [q', add_mul, sum_add_distrib, sum_mul]
      rw [hreorder, sum_congr rfl heach, sum_neg_distrib, ← mul_sum, sub_eq_add_neg]
    rw [hchange]
    linarith [mul_le_mul_of_nonneg_left hsum he.le]

omit [DecidableEq ι] in
private lemma isClosed_admissible (w : ι → ℝ) (ν : Fin N → ℝ) :
    IsClosed {q : Table ι N | Admissible w ν q} := by
  have hset : {q : Table ι N | Admissible w ν q} =
      ((⋂ i, ⋂ j, {q : Table ι N | 0 ≤ q i j}) ∩
        (⋂ i, {q : Table ι N | rowTot q i = w i})) ∩
        (⋂ j, {q : Table ι N | colTot q j = ν j}) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.nonneg, h.row⟩, h.col⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [hset]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_eq (by unfold rowTot; fun_prop) continuous_const
  · exact isClosed_iInter fun j => isClosed_eq (by unfold colTot; fun_prop) continuous_const

/-- Sharp grid-uniform two-date arithmetic Asian-call bound.

The row label i carries first-date price s i and the column j carries terminal price y j.
Admissibility fixes the two quoted marginals. Feasibility also sets every unnormalised
row moment of y j - s i to zero, the two-date martingale condition. -/
theorem two_date_asian_call_bound {y : ℕ → ℝ}
    {s w : ι → ℝ} {ν : Fin N → ℝ} {p f : Table ι N}
    (hp : Admissible w ν p) (hpMass : (∑ i, rowTot p i) = 1)
    (hf : Feasible y s w ν f) (K : ℝ) :
    ∃ q, Feasible y s w ν q ∧ (∑ i, rowTot q i) = 1 ∧
      twoDatePrice y s K p - twoDatePrice y s K q ≤ totDefect y s p / 4 := by
  classical
  let D := totDefect (N := N) y s
  let V := twoDatePrice (N := N) y s K
  let S : Set (Table ι N) := {q | Admissible w ν q ∧ V p - V q ≤ (D p - D q) / 4}
  have hpS : p ∈ S := ⟨hp, by simp⟩
  have hDcont : Continuous D := by unfold D totDefect defect; fun_prop
  have hVcont : Continuous V := by unfold V twoDatePrice; fun_prop
  have hclosed : IsClosed S :=
    (isClosed_admissible w ν).inter
      (isClosed_le (continuous_const.sub hVcont) ((continuous_const.sub hDcont).div_const 4))
  have hbox : S ⊆ Set.Icc 0 (fun i _ => w i) := by
    intro q hq
    refine ⟨hq.1.nonneg, fun i j => ?_⟩
    change q i j ≤ w i
    rw [← hq.1.row i]
    exact single_le_sum (fun j' _ => hq.1.nonneg i j') (mem_univ j)
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed hbox
  obtain ⟨q, hqS, hmin⟩ := hcompact.exists_isMinOn ⟨p, hpS⟩ hDcont.continuousOn
  have hz : D q = 0 := by
    by_contra hne
    have hpos : 0 < D q := lt_of_le_of_ne (sum_nonneg fun i _ => abs_nonneg _) (Ne.symm hne)
    obtain ⟨e, he, q', hq', hD', hstep⟩ := two_date_chain_step hqS.1 hf K hpos
    have hD' : D q' = D q - 2 * e := hD'
    have hstep : V q - V q' ≤ e / 2 := hstep
    have hq'S : q' ∈ S := by
      refine ⟨hq', ?_⟩
      rw [hD']
      linarith [hqS.2]
    have hle : D q ≤ D q' := isMinOn_iff.mp hmin q' hq'S
    linarith
  have hmart (i : ι) : defect y s q i = 0 := by
    apply abs_eq_zero.mp
    exact (sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (defect y s q i))).mp hz i (mem_univ i)
  refine ⟨q, ⟨hqS.1, hmart⟩, ?_, ?_⟩
  · simpa only [hp.row, hqS.1.row] using hpMass
  · have h := hqS.2
    rw [hz, sub_zero] at h
    exact h

#check two_date_asian_call_bound
#print axioms two_date_asian_call_bound

end

end F05.Repair
