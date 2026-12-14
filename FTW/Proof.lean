import Mathlib.Tactic

/-!
# Reward sensitivity in an observable M/M/1 feedback queue

Time is in mean service units. a = λ/μ. The tagged customer's no-reneging
cost is the limit of the cost up to the first n uniformisation events.
Index i is the tagged position and j is the number present. We include
the extra deviation layer j = m+2, even at p=0 where it is immaterial.
-/

noncomputable section
open Filter Topology Set

namespace Feedback

abbrev Table := ℕ → ℕ → ℝ

structure Rates (a q p : ℝ) : Prop where
  arr : 0 ≤ a
  suc : 0 < q
  prob : q ≤ 1
  mix : p ∈ Icc (0 : ℝ) 1

def rate (m : ℕ) (a p : ℝ) (j : ℕ) : ℝ :=
  if j < m then a else if j = m then a*p else 0

def service (q : ℝ) (w : Table) (i j : ℕ) : ℝ :=
  if i = 1 then (1-q)*w j j else q*w (i-1) (j-1) + (1-q)*w (i-1) j

def next (m : ℕ) (a q p : ℝ) (w : Table) (i j : ℕ) : ℝ :=
  rate m a p j * w i (j+1) + (a-rate m a p j) * w i j + service q w i j

/-- Equation (3.1) after cancelling self-loops and scaling by μ. -/
def Rows (m : ℕ) (a q p : ℝ) (w : Table) : Prop :=
  ∀ i j, 1 ≤ i → i ≤ j → j ≤ m+2 →
    (1 + rate m a p j)*w i j = 1 + rate m a p j*w i (j+1) + service q w i j

def cost (m : ℕ) (a q p : ℝ) : ℕ → Table
  | 0 => fun _ _ => 0
  | n+1 => fun i j => (1 + next m a q p (cost m a q p n) i j) / (1+a)

def W (m : ℕ) (a q p : ℝ) (i j : ℕ) : ℝ := ⨆ n, cost m a q p n i j

variable {m i j : ℕ} {a q p t : ℝ}

lemma Rates.bounds (h : Rates a q p) (m j : ℕ) :
    0 ≤ rate m a p j ∧ rate m a p j ≤ a := by
  unfold rate
  split_ifs
  · exact ⟨h.arr, le_rfl⟩
  · exact ⟨mul_nonneg h.arr h.mix.1, mul_le_of_le_one_right h.arr h.mix.2⟩
  · exact ⟨le_rfl, h.arr⟩

lemma rate_zero (a p : ℝ) (hj : m < j) : rate m a p j = 0 := by
  simp [rate, hj.ne', (show ¬j < m by omega)]

lemma Rates.den (h : Rates a q p) : 0 < 1+a := by linarith [h.arr]

lemma cost_step (h : Rates a q p) (m n i j : ℕ) :
    (1+a)*cost m a q p (n+1) i j = 1 + next m a q p (cost m a q p n) i j := by
  rw [cost, mul_div_cancel₀ _ h.den.ne']

private lemma next_bound (h : Rates a q p) {u v : Table} {c : ℝ} (hc : 0 ≤ c)
    (H : ∀ i j, 1 ≤ i → i ≤ j → j ≤ m+2 → u i j ≤ v i j + c)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m+2) :
    next m a q p u i j ≤ next m a q p v i j + (1+a)*c := by
  obtain ⟨hr,hs⟩ := h.bounds m j
  have hu : rate m a p j * u i (j+1) ≤ rate m a p j * (v i (j+1)+c) := by
    by_cases hj' : j ≤ m
    · exact mul_le_mul_of_nonneg_left (H i (j+1) hi (by omega) (by omega)) hr
    · rw [rate_zero a p (show m < j by omega), zero_mul, zero_mul]
  have hv := mul_le_mul_of_nonneg_left (H i j hi hij hj) (sub_nonneg.mpr hs)
  have hw : service q u i j ≤ service q v i j + c := by
    unfold service
    split
    · linarith only [mul_le_mul_of_nonneg_left (H j j (by omega) le_rfl hj)
        (sub_nonneg.mpr h.prob), mul_nonneg h.suc.le hc]
    · linarith only [mul_le_mul_of_nonneg_left (H (i-1) (j-1) (by omega) (by omega)
        (by omega)) h.suc.le, mul_le_mul_of_nonneg_left
        (H (i-1) j (by omega) (by omega) hj) (sub_nonneg.mpr h.prob)]
  unfold next
  linarith only [hu,hv,hw]

/-- Comparison for the finite first-step system. A positive maximum of
the difference is impossible, by induction on the position of the tag. -/
theorem compare_rows (h : Rates a q p) {u v : Table}
    (H : ∀ i j, 1 ≤ i → i ≤ j → j ≤ m+2 →
      (1+a)*(u i j - v i j) ≤ next m a q p u i j - next m a q p v i j)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m+2) : u i j ≤ v i j := by
  let grid := ((Finset.range (m+3)) ×ˢ (Finset.range (m+3))).filter
    (fun x => 1 ≤ x.1 ∧ x.1 ≤ x.2)
  have mem (k l : ℕ) : (k,l) ∈ grid ↔ 1 ≤ k ∧ k ≤ l ∧ l ≤ m+2 := by
    simp only [grid, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  obtain ⟨⟨k,l⟩,hk,hm⟩ := grid.exists_max_image (fun x => u x.1 x.2 - v x.1 x.2)
    ⟨(i,j), (mem _ _).2 ⟨hi,hij,hj⟩⟩
  let c := u k l - v k l
  have bd (x y : ℕ) (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ m+2) :
      u x y - v x y ≤ c := hm (x,y) ((mem _ _).2 ⟨hx,hxy,hy⟩)
  by_contra! hn
  have hc : 0 < c := lt_of_lt_of_le (sub_pos.mpr hn) (bd i j hi hij hj)
  have strict (x y : ℕ) (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ m+2) :
      u x y - v x y < c := by
    induction x using Nat.strong_induction_on generalizing y with
    | h x ih =>
      obtain ⟨hr,hs⟩ := h.bounds m y
      have up : rate m a p y * (u x (y+1)-v x (y+1)) ≤ rate m a p y * c := by
        by_cases hy' : y ≤ m
        · exact mul_le_mul_of_nonneg_left (bd x _ hx (by omega) (by omega)) hr
        · rw [rate_zero a p (show m < y by omega), zero_mul, zero_mul]
      have stay := mul_le_mul_of_nonneg_left (bd x y hx hxy hy) (sub_nonneg.mpr hs)
      have sv : service q u x y - service q v x y < c := by
        unfold service
        split
        · linarith only [mul_le_mul_of_nonneg_left (bd y y (by omega) le_rfl hy)
            (sub_nonneg.mpr h.prob), mul_pos h.suc hc]
        · linarith only [mul_lt_mul_of_pos_left
            (ih (x-1) (by omega) (y-1) (by omega) (by omega) (by omega)) h.suc,
            mul_le_mul_of_nonneg_left (bd (x-1) y (by omega) (by omega) hy)
              (sub_nonneg.mpr h.prob)]
      have hh := H x y hx hxy hy
      unfold next at hh
      apply lt_of_mul_lt_mul_left _ h.den.le
      linarith only [up,stay,sv,hh]
  obtain ⟨hk1,hkl,hl⟩ := (mem k l).1 hk
  exact lt_irrefl _ (strict k l hk1 hkl hl)

theorem rows_unique (h : Rates a q p) {u v : Table}
    (hu : Rows m a q p u) (hv : Rows m a q p v)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m+2) : u i j = v i j := by
  have sub {x y : Table} (hx : Rows m a q p x) (hy : Rows m a q p y) : x i j ≤ y i j := by
    apply compare_rows h _ hi hij hj
    intro k l hk hkl hl
    unfold next
    linarith only [hx k l hk hkl hl, hy k l hk hkl hl]
  exact le_antisymm (sub hu hv) (sub hv hu)

/-! Finite-horizon convergence, including a bound on each increment. -/

def barrier (m : ℕ) (q : ℝ) (i : ℕ) : ℝ := i + ((m:ℝ)+2)/q

lemma cost_inc (h : Rates a q p) (m n : ℕ) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m+2) :
    cost m a q p n i j ≤ cost m a q p (n+1) i j ∧
    cost m a q p (n+1) i j ≤ cost m a q p n i j + 1/(1+a) := by
  induction n generalizing i j with
  | zero =>
    simp only [cost, next, service, mul_zero, ite_self, add_zero, zero_add]
    exact ⟨one_div_nonneg.mpr h.den.le, le_rfl⟩
  | succ n ih =>
    have h₁ := next_bound (m := m) (u := cost m a q p n) (v := cost m a q p (n+1))
      h (le_refl (0:ℝ)) (fun x y hx hxy hy => by simpa using (ih hx hxy hy).1) hi hij hj
    have h₂ := next_bound (m := m) (u := cost m a q p (n+1)) (v := cost m a q p n)
      h (one_div_nonneg.mpr h.den.le) (fun _ _ hx hxy hy => (ih hx hxy hy).2) hi hij hj
    constructor
    · apply le_of_mul_le_mul_left _ h.den
      linarith only [h₁, cost_step h m (n+1) i j, cost_step h m n i j]
    · apply le_of_mul_le_mul_left _ h.den
      linarith only [h₂, cost_step h m (n+1) i j, cost_step h m n i j]

lemma cost_le (h : Rates a q p) (m n : ℕ) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m+2) :
    cost m a q p n i j ≤ barrier m q i := by
  induction n generalizing i j with
  | zero =>
    have := h.suc
    simp only [cost, barrier]
    positivity
  | succ n ih =>
    have hu := next_bound (m := m) (u := cost m a q p n) (v := fun i _ => barrier m q i)
      h (le_refl (0:ℝ)) (fun _ _ hx hxy hy => by simpa using ih hx hxy hy) hi hij hj
    have hs : 1 + service q (fun i _ => barrier m q i) i j ≤ barrier m q i := by
      unfold service barrier
      split
      · subst i
        push_cast
        have hj' : (j:ℝ) ≤ (m:ℝ)+2 := by exact_mod_cast hj
        linarith only [hj', mul_div_cancel₀ ((m:ℝ)+2) h.suc.ne',
          mul_nonneg h.suc.le (Nat.cast_nonneg (α := ℝ) j)]
      · simp only [Nat.cast_sub hi]
        push_cast
        exact le_of_eq (by ring)
    apply le_of_mul_le_mul_left _ h.den
    rw [cost_step h]
    unfold next at *
    linarith only [hu,hs]

theorem cost_limit (h : Rates a q p) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m+2) :
    Tendsto (fun n => cost m a q p n i j) atTop (𝓝 (W m a q p i j)) := by
  apply tendsto_atTop_ciSup
  · exact monotone_nat_of_le_succ (fun n => (cost_inc h m n hi hij hj).1)
  · exact ⟨barrier m q i, by rintro _ ⟨n, rfl⟩; exact cost_le h m n hi hij hj⟩

lemma W_bounds (h : Rates a q p) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m+2) :
    0 ≤ W m a q p i j ∧ W m a q p i j ≤ barrier m q (m+2) := by
  have lim := cost_limit h hi hij hj
  constructor
  · have mon : Monotone (fun n => cost m a q p n i j) :=
      monotone_nat_of_le_succ (fun n => (cost_inc h m n hi hij hj).1)
    exact ge_of_tendsto lim (Eventually.of_forall (fun n => mon (Nat.zero_le n)))
  · apply le_of_tendsto lim
    apply Eventually.of_forall
    intro n
    exact (cost_le h m n hi hij hj).trans
      (add_le_add_right (Nat.cast_le.mpr (hij.trans hj)) _)

theorem W_rows (h : Rates a q p) (m : ℕ) : Rows m a q p (W m a q p) := by
  intro i j hi hij hj
  have base := cost_limit h hi hij hj
  have up : Tendsto (fun n => rate m a p j * cost m a q p n i (j+1)) atTop
      (𝓝 (rate m a p j * W m a q p i (j+1))) := by
    by_cases hj' : j ≤ m
    · exact (cost_limit h hi (show i ≤ j+1 by omega) (show j+1 ≤ m+2 by omega)).const_mul _
    · simp only [rate_zero a p (show m < j by omega), zero_mul]
      exact tendsto_const_nhds
  have sv : Tendsto (fun n => service q (cost m a q p n) i j) atTop
      (𝓝 (service q (W m a q p) i j)) := by
    unfold service
    by_cases hi' : i = 1
    · simp only [if_pos hi']
      exact (cost_limit h (show 1 ≤ j by omega) le_rfl hj).const_mul _
    · simp only [if_neg hi']
      exact ((cost_limit h (show 1 ≤ i-1 by omega) (show i-1 ≤ j-1 by omega)
        (show j-1 ≤ m+2 by omega)).const_mul q).add
        ((cost_limit h (show 1 ≤ i-1 by omega) (show i-1 ≤ j by omega) hj).const_mul (1-q))
  have eq : (1+a)*W m a q p i j = 1 + next m a q p (W m a q p) i j := by
    apply tendsto_nhds_unique ((base.comp (tendsto_add_atTop_nat 1)).const_mul (1+a))
    exact (((up.add (base.const_mul (a-rate m a p j))).add sv).const_add 1).congr'
      (Eventually.of_forall (fun n => (cost_step h m n i j).symm))
  unfold next at eq
  linarith only [eq]

#print axioms rows_unique
#print axioms cost_limit
#print axioms W_rows

/-- An added customer behind the tag, or one extra customer in front. -/
def Ordered (m : ℕ) (u : Table) : Prop :=
  ∀ i j, 1 ≤ i → i ≤ j → j ≤ m+1 →
    u i j ≤ u i (j+1) ∧ u i j ≤ u (i+1) (j+1)

private lemma up_nn (h : Rates a q p) {u : Table} (hu : Ordered m u)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m+2) :
    0 ≤ rate m a p j * (u i (j+1) - u i j) := by
  by_cases hj' : j ≤ m
  · exact mul_nonneg (h.bounds m j).1 (sub_nonneg.mpr (hu i j hi hij (by omega)).1)
  · simp only [rate_zero a p (show m < j by omega), zero_mul, le_refl]

lemma cost_order (h : Rates a q p) (m n : ℕ) : Ordered m (cost m a q p n) := by
  induction n with
  | zero => intro _ _ _ _ _; exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    intro i j hi hij hj
    let u := cost m a q p n
    obtain ⟨hu,hd⟩ := ih i j hi hij hj
    constructor
    · have sv : service q u i j ≤ service q u i (j+1) := by
        unfold service
        split
        · exact mul_le_mul_of_nonneg_left (ih j j (by omega) le_rfl hj).2 (sub_nonneg.mpr h.prob)
        · simp only [Nat.add_sub_cancel]
          apply add_le_add _ (mul_le_mul_of_nonneg_left
            (ih (i-1) j (by omega) (by omega) hj).1 (sub_nonneg.mpr h.prob))
          apply mul_le_mul_of_nonneg_left _ h.suc.le
          simpa only [Nat.sub_add_cancel (show 1 ≤ j by omega)] using
            (ih (i-1) (j-1) (by omega) (by omega) (by omega)).1
      apply le_of_mul_le_mul_left _ h.den
      rw [cost_step h, cost_step h]
      have hn := up_nn h ih hi (show i ≤ j+1 by omega) (by omega)
      have hp := mul_nonneg (sub_nonneg.mpr (h.bounds m j).2) (sub_nonneg.mpr hu)
      unfold next
      dsimp [u] at sv
      linarith only [hp,hn,sv]
    · have hu' := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h.prob)
      have hd' := mul_le_mul_of_nonneg_left hd h.arr
      have hn := up_nn h ih (show 1 ≤ i+1 by omega) (show i+1 ≤ j+1 by omega) (by omega)
      have inc := mul_le_mul_of_nonneg_left (cost_inc h m n hi hij (by omega)).2 h.den.le
      rw [mul_add, mul_one_div, div_self h.den.ne'] at inc
      apply le_of_mul_le_mul_left _ h.den
      rw [cost_step h m n (i+1) (j+1)]
      simp only [next, service, if_neg (show i+1 ≠ 1 by omega), Nat.add_sub_cancel]
      linarith only [inc,hn,hu',hd']

theorem W_order (h : Rates a q p) (m : ℕ) : Ordered m (W m a q p) := by
  intro i j hi hij hj
  have b := cost_limit h hi hij (show j ≤ m+2 by omega)
  exact ⟨le_of_tendsto_of_tendsto' b
    (cost_limit h hi (show i ≤ j+1 by omega) (by omega))
    (fun n => (cost_order h m n i j hi hij hj).1),
    le_of_tendsto_of_tendsto' b
    (cost_limit h (show 1 ≤ i+1 by omega) (show i+1 ≤ j+1 by omega) (by omega))
    (fun n => (cost_order h m n i j hi hij hj).2)⟩

theorem diagonal_step (h : Rates a q p) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m+1) :
    W m a q p (i+1) (j+1) - W m a q p i j =
      1 + (1-q)*(W m a q p i (j+1) - W m a q p i j) +
      rate m a p (j+1)*(W m a q p (i+1) (j+2) - W m a q p (i+1) (j+1)) := by
  have he := W_rows h m (i+1) (j+1) (by omega) (by omega) (by omega)
  simp only [service, if_neg (show i+1 ≠ 1 by omega), Nat.add_sub_cancel] at he
  linarith only [he]

theorem join_strict (h : Rates a q p) (hj : 1 ≤ j) (hm : j ≤ m+1) :
    W m a q p j j < W m a q p (j+1) (j+1) := by
  apply sub_pos.mp
  rw [diagonal_step h hj le_rfl hm]
  have hp := mul_nonneg (sub_nonneg.mpr h.prob)
    (sub_nonneg.mpr (W_order h m j j hj le_rfl hm).1)
  have hn := up_nn h (W_order h m) (show 1 ≤ j+1 by omega) le_rfl (by omega)
  linarith only [hp,hn]

theorem behind_strict (h : Rates a q p) (hq : q < 1)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m+1) :
    W m a q p i j < W m a q p i (j+1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hs : service q (W m a q p) i j < service q (W m a q p) i (j+1) := by
      unfold service
      split
      · exact mul_lt_mul_of_pos_left (join_strict h (by omega) hj) (sub_pos.mpr hq)
      · simp only [Nat.add_sub_cancel]
        apply add_lt_add_of_le_of_lt _ (mul_lt_mul_of_pos_left
          (ih (i-1) (by omega) (by omega) (by omega)) (sub_pos.mpr hq))
        apply mul_le_mul_of_nonneg_left _ h.suc.le
        simpa only [Nat.sub_add_cancel (show 1 ≤ j by omega)] using
          (W_order h m (i-1) (j-1) (by omega) (by omega) (by omega)).1
    have hn := up_nn h (W_order h m) hi (show i ≤ j+1 by omega) (by omega)
    have hr := (h.bounds m j).1
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1 + rate m a p j by positivity)
    linarith only [W_rows h m i j hi hij (by omega), W_rows h m i (j+1) hi (by omega)
      (by omega), hs, hn]

#print axioms join_strict
#print axioms behind_strict

/-! Strict order of the mixed rewards. -/

private lemma residual (h : Rates a q p) (t : ℝ)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m+2) :
    (1+a) * W m a q p i j - next m a q t (W m a q p) i j =
      1 + (if j = m then a*(p-t)*(W m a q p i (j+1) - W m a q p i j) else 0) := by
  have he := W_rows h m i j hi hij hj
  unfold next
  by_cases heq : j = m
  · subst j
    simp only [rate, lt_self_iff_false, if_false, if_true] at he ⊢
    linarith only [he]
  · have he' : rate m a t j = rate m a p j := by simp only [rate, if_neg heq]
    rw [if_neg heq, he']
    linarith only [he]

lemma W_mono (h : Rates a q p) (ht : Rates a q t) (hpt : p ≤ t)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m+2) : W m a q p i j ≤ W m a q t i j := by
  apply compare_rows ht _ hi hij hj
  intro k l hk hkl hl
  have h₁ := residual h t hk hkl hl
  have h₂ := residual ht t hk hkl hl
  by_cases eq : l = m
  · subst l
    rw [if_pos rfl] at h₁ h₂
    have hn := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos h.arr (sub_nonpos.mpr hpt))
      (sub_nonneg.mpr (W_order h m k m hk hkl (by omega)).1)
    linarith only [h₁,h₂,hn]
  · rw [if_neg eq] at h₁ h₂
    linarith only [h₁,h₂]

theorem marginal_strict (hm : 1 ≤ m) (ha : 0 < a) (hq : q ∈ Ioo (0:ℝ) 1) :
    StrictMonoOn (fun p => W m a q p (m+1) (m+1)) (Icc (0:ℝ) 1) := by
  intro p hp t ht hpt
  have H : Rates a q p := ⟨ha.le,hq.1,hq.2.le,hp⟩
  have T : Rates a q t := ⟨ha.le,hq.1,hq.2.le,ht⟩
  have Hm : W m a q p m m < W m a q t m m := by
    have h₁ := residual H t hm le_rfl (show m ≤ m+2 by omega)
    have h₂ := residual T t hm le_rfl (show m ≤ m+2 by omega)
    rw [if_pos rfl] at h₁ h₂
    have hn := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha (sub_neg.mpr hpt))
      (sub_pos.mpr (behind_strict H hq.2 hm le_rfl (show m ≤ m+1 by omega)))
    have hn' := next_bound (m := m) (u := W m a q p) (v := W m a q t) T (le_refl (0:ℝ))
      (fun _ _ hx hxy hy => by simpa using W_mono H T hpt.le hx hxy hy)
      hm le_rfl (show m ≤ m+2 by omega)
    apply lt_of_mul_lt_mul_left _ H.den.le
    linarith only [h₁,h₂,hn,hn']
  have top {u : ℝ} (hu : Rates a q u) :
      W m a q u (m+1) (m+1) = 1 + (q*W m a q u m m + (1-q)*W m a q u m (m+1)) := by
    have e := W_rows hu m (m+1) (m+1) (by omega) le_rfl (by omega)
    simpa only [service, if_neg (show m+1 ≠ 1 by omega), Nat.add_sub_cancel,
      rate_zero a u (show m < m+1 by omega), zero_mul, add_zero, one_mul] using e
  dsimp
  rw [top H,top T]
  exact add_lt_add_left (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left Hm hq.1)
    (mul_le_mul_of_nonneg_left (W_mono H T hpt.le hm (show m ≤ m+1 by omega) (show m+1 ≤ m+2 by omega))
      (sub_nonneg.mpr hq.2.le))) _

private lemma next_scale (m : ℕ) (a q p k : ℝ) (w : Table) (i j : ℕ) :
    next m a q p (fun x y => k * w x y) i j = k * next m a q p w i j := by
  unfold next service
  split <;> ring

private lemma W_diff (h : Rates a q p) (ht : Rates a q t)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m+2) :
    W m a q p i j - W m a q t i j ≤ |p-t| * (a * (barrier m q (m+2))^2) := by
  let B := barrier m q (m+2)
  let K := 1 + a*|p-t| * B
  have hK : W m a q p i j ≤ K * W m a q t i j := by
    apply compare_rows (v := fun x y => K * W m a q t x y) ht _ hi hij hj
    intro k l hk hkl hl
    rw [next_scale]
    have e₁ := residual h t hk hkl hl
    have e₂ := residual ht t hk hkl hl
    simp only [sub_self, mul_zero, zero_mul, ite_self, add_zero] at e₂
    have he : (1+a)*W m a q p k l - next m a q t (W m a q p) k l ≤ K := by
      rw [e₁]
      by_cases eq : l = m
      · subst l
        rw [if_pos rfl]
        apply add_le_add_left
        exact mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) h.arr)
          (sub_le_self _ (W_bounds h hk hkl hl).1 |>.trans
            (W_bounds h hk (show k ≤ m+1 by omega) (by omega)).2)
          (sub_nonneg.mpr (W_order h m k m hk hkl (by omega)).1)
          (mul_nonneg h.arr (abs_nonneg _))
      · rw [if_neg eq]
        have hB : 0 ≤ B := (W_bounds h hk hkl hl).1.trans (W_bounds h hk hkl hl).2
        exact add_le_add_left (mul_nonneg (mul_nonneg h.arr (abs_nonneg _)) hB) _
    dsimp only
    linear_combination he - K * e₂
  have hB : 0 ≤ B := (W_bounds h hi hij hj).1.trans (W_bounds h hi hij hj).2
  have hn := mul_le_mul_of_nonneg_left (W_bounds ht hi hij hj).2
    (mul_nonneg (mul_nonneg h.arr (abs_nonneg (p-t))) hB)
  dsimp [K,B] at hn hK
  linarith only [hK, hn]

theorem W_continuous (ha : 0 ≤ a) (hq : q ∈ Ioc (0:ℝ) 1)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m+2) :
    ContinuousOn (fun p => W m a q p i j) (Icc (0:ℝ) 1) := by
  intro p hp
  have h : Rates a q p := ⟨ha,hq.1,hq.2,hp⟩
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let K := a * (barrier m q (m+2))^2
  have hK : 0 < K + 1 := by dsimp [K]; positivity
  refine ⟨ε/(K+1), by positivity, ?_⟩
  intro t ht hd
  have H : Rates a q t := ⟨ha,hq.1,hq.2,ht⟩
  rw [Real.dist_eq, lt_div_iff₀ hK] at hd
  have hlt : |t-p| * K < ε := by linarith only [hd, abs_nonneg (t-p)]
  have h₂ := W_diff h H hi hij hj
  rw [abs_sub_comm] at h₂
  rw [Real.dist_eq, abs_lt]
  exact ⟨neg_lt.mp (by simpa only [neg_sub] using h₂.trans_lt hlt),
    (W_diff H h hi hij hj).trans_lt hlt⟩

#print axioms marginal_strict
#print axioms W_continuous

/-! Theorem 3.1 on the open mixed interval. R and z are in physical
units. The argument a is the dimensionless λ/μ, not the traffic intensity. -/

def reward (m : ℕ) (a q μ p : ℝ) : ℝ := W m a q p (m+1) (m+1) / μ

def payoff (a q μ p R : ℝ) (m : ℕ) : ℝ := R - W m a q p m m / μ

def gap (m : ℕ) (a q p : ℝ) : ℝ := W m a q p (m+1) (m+1) - W m a q p m m

def interval (m : ℕ) (a q μ : ℝ) : Set ℝ :=
  Ioo (reward m a q μ 0) (reward m a q μ 1)

/-- Best responses at every observable joining position under threshold m+p. -/
structure Mixed (m : ℕ) (a q μ R p : ℝ) : Prop where
  interior : p ∈ Ioo (0:ℝ) 1
  join : ∀ k, 1 ≤ k → k ≤ m → W m a q p k k / μ < R
  indifferent : reward m a q μ p = R
  balk : R < W m a q p (m+2) (m+2) / μ

def Paradox (m : ℕ) (a q μ : ℝ) : Prop :=
  ∀ R S p t, R ∈ interval m a q μ → S ∈ interval m a q μ → R < S →
    Mixed m a q μ R p → Mixed m a q μ S t → payoff a q μ t S m < payoff a q μ p R m

variable {μ R S : ℝ}

theorem reward_strict (hm : 1 ≤ m) (ha : 0 < a) (hq : q ∈ Ioo (0:ℝ) 1) (hμ : 0 < μ) :
    StrictMonoOn (reward m a q μ) (Icc (0:ℝ) 1) :=
  fun _ hp _ ht hpt => div_lt_div_of_pos_right (marginal_strict hm ha hq hp ht hpt) hμ

theorem mixed_of_p (hm : 1 ≤ m) (ha : 0 < a) (hq : q ∈ Ioo (0:ℝ) 1)
    (hμ : 0 < μ) (hp : p ∈ Ioo (0:ℝ) 1) :
    reward m a q μ p ∈ interval m a q μ ∧ Mixed m a q μ (reward m a q μ p) p := by
  have H : Rates a q p := ⟨ha.le,hq.1,hq.2.le,Ioo_subset_Icc_self hp⟩
  have hs := reward_strict hm ha hq hμ
  refine ⟨⟨hs (left_mem_Icc.mpr zero_le_one) H.mix hp.1,
    hs H.mix (right_mem_Icc.mpr zero_le_one) hp.2⟩, hp, ?_, rfl, ?_⟩
  · intro k hk hkm
    apply div_lt_div_of_pos_right _ hμ
    have chain (l : ℕ) (hkl : k ≤ l) (hl : l ≤ m) :
        W m a q p k k < W m a q p (l+1) (l+1) := by
      induction l, hkl using Nat.le_induction with
      | base => exact join_strict H hk (by omega)
      | succ l _ ih => exact (ih (by omega)).trans (join_strict H (by omega) (by omega))
    exact chain m hkm le_rfl
  · exact div_lt_div_of_pos_right (join_strict H (by omega) le_rfl) hμ

theorem unique_mixed (hm : 1 ≤ m) (ha : 0 < a) (hq : q ∈ Ioo (0:ℝ) 1)
    (hμ : 0 < μ) (hr : R ∈ interval m a q μ) : ∃! p, Mixed m a q μ R p := by
  have hc : ContinuousOn (reward m a q μ) (Icc (0:ℝ) 1) :=
    (W_continuous ha.le (show q ∈ Ioc (0:ℝ) 1 from ⟨hq.1,hq.2.le⟩)
      (show 1 ≤ m+1 by omega) le_rfl (show m+1 ≤ m+2 by omega)).div_const μ
  obtain ⟨p,hp,e⟩ := intermediate_value_Icc zero_le_one hc (Ioo_subset_Icc_self hr)
  have hi : p ∈ Ioo (0:ℝ) 1 := by
    constructor
    · exact lt_of_le_of_ne hp.1 (by rintro rfl; exact hr.1.ne e)
    · exact lt_of_le_of_ne hp.2 (by rintro rfl; exact hr.2.ne e.symm)
  refine ⟨p, e ▸ (mixed_of_p hm ha hq hμ hi).2, ?_⟩
  intro t ht
  exact (reward_strict hm ha hq hμ).injOn (Ioo_subset_Icc_self ht.interior) hp
    (ht.indifferent.trans e.symm)

lemma Mixed.eq_gap (h : Mixed m a q μ R p) : payoff a q μ p R m = gap m a q p / μ := by
  rw [payoff, ← h.indifferent, reward, gap, sub_div]

theorem paradox_iff (hm : 1 ≤ m) (ha : 0 < a) (hq : q ∈ Ioo (0:ℝ) 1)
    (hμ : 0 < μ) :
    Paradox m a q μ ↔ StrictAntiOn (gap m a q) (Ioo (0:ℝ) 1) := by
  have hs := reward_strict hm ha hq hμ
  constructor
  · intro h p hp t ht hpt
    obtain ⟨h₁,h₂⟩ := mixed_of_p hm ha hq hμ hp
    obtain ⟨h₃,h₄⟩ := mixed_of_p hm ha hq hμ ht
    have hz := h _ _ p t h₁ h₃ (hs (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self ht) hpt) h₂ h₄
    rw [h₂.eq_gap,h₄.eq_gap] at hz
    exact (div_lt_div_iff_of_pos_right hμ).mp hz
  · intro h R S p t _ _ hrs hp ht
    rw [hp.eq_gap,ht.eq_gap]
    rw [← hp.indifferent, ← ht.indifferent] at hrs
    exact div_lt_div_of_pos_right (h hp.interior ht.interior
      ((hs.lt_iff_lt (Ioo_subset_Icc_self hp.interior)
        (Ioo_subset_Icc_self ht.interior)).mp hrs)) hμ

#print axioms unique_mixed
#print axioms paradox_iff
end Feedback

namespace Feedback

/-! The two original small cases of Paradox 5.1, with time measured in service
units, a = λ/μ, b = ap. Their gap formulas use only rows of (3.1). -/

noncomputable def gapOne (q b : ℝ) : ℝ :=
  (1 + b) / (1 + b - (1 - q)^2)

private lemma denOne_pos {q b : ℝ} (hq : 0 < q) (hq1 : q < 1) (hb : 0 ≤ b) :
    0 < 1 + b - (1 - q)^2 := by
  nlinarith

theorem one_gap {b q : ℝ} {w : ℕ → ℕ → ℝ}
    (hb : 0 ≤ b) (hq : 0 < q) (hq1 : q < 1)
    (h11 : (1 + b) * w 1 1 = 1 + b * w 1 2 + (1-q) * w 1 1)
    (h12 : w 1 2 = 1 + (1-q) * w 2 2)
    (h22 : w 2 2 = 1 + (q * w 1 1 + (1-q) * w 1 2)) :
    w 2 2 - w 1 1 = gapOne q b := by
  apply (eq_div_iff (denOne_pos hq hq1 hb).ne').2
  linear_combination (1 + b) * h22 + (1 - q) * (h12 - h11)

theorem one_gap_strict {q b c : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hb : 0 ≤ b) (hbc : b < c) : gapOne q c < gapOne q b := by
  apply (div_lt_div_iff₀ (denOne_pos hq hq1 (hb.trans hbc.le)) (denOne_pos hq hq1 hb)).2
  have hr : 0 < 1 - q := sub_pos.mpr hq1
  have hd : 0 < c - b := sub_pos.mpr hbc
  linarith only [show 0 < (c - b) * (1 - q)^2 by positivity]

noncomputable def coefTwo (q : ℝ) : ℝ := q * (1 + (1-q) + (1-q)^2)

noncomputable def numTwo (a q b : ℝ) : ℝ :=
  a * (1-q) + coefTwo q + 2 * b * q

noncomputable def denTwo (a q b : ℝ) : ℝ :=
  (1 + b) * (a + coefTwo q + b * (a + q))

noncomputable def gapTwo (a q b : ℝ) : ℝ :=
  denTwo a q b / (denTwo a q b - (1-q)^2 * numTwo a q b)

private lemma coefTwo_pos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : 0 < coefTwo q := by
  have hr : 0 < 1 - q := sub_pos.mpr hq1
  unfold coefTwo
  positivity

private lemma denTwo_pos {a q b : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hq1 : q < 1) (hb : 0 ≤ b) :
    0 < denTwo a q b - (1 - q)^2 * numTwo a q b := by
  have hr : 0 < 1 - q := sub_pos.mpr hq1
  have ht := coefTwo_pos hq hq1
  rw [show denTwo a q b - (1 - q)^2 * numTwo a q b =
      coefTwo q * (a + q * (1 + (1-q))) + b * (2*a + q * (2 + (1-q)*q))
        + b^2 * (a+q) by unfold denTwo numTwo coefTwo; ring]
  positivity

theorem two_gap {a b q : ℝ} {w : ℕ → ℕ → ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hq : 0 < q) (hq1 : q < 1)
    (h11 : (1 + a) * w 1 1 = 1 + a * w 1 2 + (1-q) * w 1 1)
    (h12 : (1 + b) * w 1 2 = 1 + b * w 1 3 + (1-q) * w 2 2)
    (h22 : (1 + b) * w 2 2 = 1 + b * w 2 3 + (q * w 1 1 + (1-q) * w 1 2))
    (h13 : w 1 3 = 1 + (1-q) * w 3 3)
    (h23 : w 2 3 = 1 + (q * w 1 2 + (1-q) * w 1 3))
    (h33 : w 3 3 = 1 + (q * w 2 2 + (1-q) * w 2 3)) :
    w 3 3 - w 2 2 = gapTwo a q b := by
  let r := 1 - q
  let G := w 3 3 - w 2 2
  let U := w 1 3 - w 1 2
  let V := w 2 3 - w 2 2
  let T := w 1 2 - w 1 1
  let A := a + q * (1 + r)
  have hG : G = 1 + r * V := by
    unfold G r V
    linear_combination h33
  have hU : (1 + b) * U = r * G := by
    unfold U r G
    linear_combination h13 - h12
  have hV : (1 + b) * V = q * T + r * U := by
    unfold V T r U
    linear_combination h23 - h22
  have hT : A * T = r + b * r * V + b * U := by
    unfold A T r V U
    linear_combination h12 - h11 + (1-q) * h22
  have hE : (A + b * (a+q)) * V = q * r + (q*b + r*A) * U := by
    unfold A r at *
    linear_combination (a + q * (1 + (1-q))) * hV + q * hT
  apply (eq_div_iff (denTwo_pos ha hq hq1 hb).ne').2
  change G * _ = _
  unfold denTwo numTwo coefTwo
  unfold A r at *
  linear_combination (1+b)*(a+q*(1+(1-q))+b*(a+q))*hG +
    (1+b)*(1-q)*hE + (1-q)*(q*b + (1-q)*(a+q*(1+(1-q))))*hU

theorem two_gap_strict {a q b c : ℝ} (ha : 0 < a) (hq : 0 < q) (hq1 : q < 1)
    (hb : 0 ≤ b) (hbc : b < c) : gapTwo a q c < gapTwo a q b := by
  apply (div_lt_div_iff₀ (denTwo_pos ha hq hq1 (hb.trans hbc.le))
    (denTwo_pos ha hq hq1 hb)).2
  have hr : 0 < 1 - q := sub_pos.mpr hq1
  have ht := coefTwo_pos hq hq1
  have hc := hb.trans_lt hbc
  have hd : 0 < c - b := sub_pos.mpr hbc
  have h : 0 < numTwo a q b * denTwo a q c - numTwo a q c * denTwo a q b := by
    rw [show numTwo a q b * denTwo a q c - numTwo a q c * denTwo a q b =
      (c-b) * ((1-q) * (2*a^2 + a*q*(4 + 3*(1-q) + (1-q)^2) + q*(1 + (1-q))*coefTwo q)
        + (a+q) * ((a*(1-q) + coefTwo q) * (b+c) + 2*q*b*c)) by
          unfold numTwo denTwo coefTwo
          ring]
    positivity
  linarith only [mul_pos (pow_pos hr 2) h]

#print axioms one_gap
#print axioms one_gap_strict
#print axioms two_gap
#print axioms two_gap_strict
end Feedback

namespace Feedback
variable {a q p μ : ℝ}

theorem gap_one_eq (ha : 0 < a) (hq : q ∈ Ioo (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    gap 1 a q p = gapOne q (a*p) := by
  have H := W_rows (show Rates a q p from ⟨ha.le,hq.1,hq.2.le,hp⟩) 1
  apply one_gap (mul_nonneg ha.le hp.1) hq.1 hq.2
  · simpa [rate,service] using H 1 1 (by decide) (by decide) (by decide)
  · simpa [rate,service] using H 1 2 (by decide) (by decide) (by decide)
  · simpa [rate,service] using H 2 2 (by decide) (by decide) (by decide)

theorem gap_two_eq (ha : 0 < a) (hq : q ∈ Ioo (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    gap 2 a q p = gapTwo a q (a*p) := by
  have H := W_rows (show Rates a q p from ⟨ha.le,hq.1,hq.2.le,hp⟩) 2
  apply two_gap ha (mul_nonneg ha.le hp.1) hq.1 hq.2
  · simpa [rate,service] using H 1 1 (by decide) (by decide) (by decide)
  · simpa [rate,service] using H 1 2 (by decide) (by decide) (by decide)
  · simpa [rate,service] using H 2 2 (by decide) (by decide) (by decide)
  · simpa [rate,service] using H 1 3 (by decide) (by decide) (by decide)
  · simpa [rate,service] using H 2 3 (by decide) (by decide) (by decide)
  · simpa [rate,service] using H 3 3 (by decide) (by decide) (by decide)

theorem paradox_one_two (ha : 0 < a) (hq : q ∈ Ioo (0:ℝ) 1) (hμ : 0 < μ) :
    Paradox 1 a q μ ∧ Paradox 2 a q μ := by
  constructor
  · apply (paradox_iff (by decide : 1 ≤ 1) ha hq hμ).mpr
    intro p hp t ht hpt
    rw [gap_one_eq ha hq (Ioo_subset_Icc_self hp), gap_one_eq ha hq (Ioo_subset_Icc_self ht)]
    exact one_gap_strict hq.1 hq.2 (mul_nonneg ha.le hp.1.le) (mul_lt_mul_of_pos_left hpt ha)
  · apply (paradox_iff (by decide : 1 ≤ 2) ha hq hμ).mpr
    intro p hp t ht hpt
    rw [gap_two_eq ha hq (Ioo_subset_Icc_self hp), gap_two_eq ha hq (Ioo_subset_Icc_self ht)]
    exact two_gap_strict ha hq.1 hq.2 (mul_nonneg ha.le hp.1.le) (mul_lt_mul_of_pos_left hpt ha)

#print axioms paradox_one_two

/-! Exact certificates. Each entry is checked against its row, including
the position-five deviation. No executable arithmetic oracle is used. -/
namespace Three

private def first : Table
  | 1, 1 => 21175727668639175/20170679070362178
  | 1, 2 => 21965825126296325/20170679070362178
  | 2, 2 => 41509032151374275/20170679070362178
  | 1, 3 => 22639748975692205/20170679070362178
  | 2, 3 => 42164139721707455/20170679070362178
  | 3, 3 => 61706570915269505/20170679070362178
  | 1, 4 => 23446817694939005/20170679070362178
  | 2, 4 => 42842710794824255/20170679070362178
  | 3, 4 => 62361961634994305/20170679070362178
  | 4, 4 => 81903465614420675/20170679070362178
  | 1, 5 => 13159013027237236419365/10943292645879254120504
  | 2, 5 => 23681536132585864951365/10943292645879254120504
  | 3, 5 => 34204463678542412473765/10943292645879254120504
  | 4, 5 => 44791656218609197273925/10943292645879254120504
  | 5, 5 => 55393009533949557471525/10943292645879254120504
  | _, _ => 0

set_option maxHeartbeats 1000000 in
private lemma first_rows : Rows 3 (1/5) (24/25) (1/200) first := by
  intro i j hi hij hj
  have h₁ : 1 ≤ j := hi.trans hij
  interval_cases j <;> interval_cases i <;> norm_num [rate, service, first]

theorem first_values :
    reward 3 (1/5) (24/25) 1 (1/200) = 81903465614420675/20170679070362178 ∧
    gap 3 (1/5) (24/25) (1/200) = 3366149116525195/3361779845060363 := by
  have h : Rates (1/5) (24/25) (1/200) := by constructor <;> norm_num [mem_Icc]
  have eq (i j : ℕ) := rows_unique (i := i) (j := j) h (W_rows h 3) first_rows
  unfold reward gap
  rw [eq (i := 4) (j := 4) (by decide) le_rfl (by decide),
      eq (i := 3) (j := 3) (by decide) le_rfl (by decide)]
  norm_num [first]

private def second : Table
  | 1, 1 => 2654888537326475/2528878443532266
  | 1, 2 => 2753961298832225/2528878443532266
  | 2, 2 => 5204173753193375/2528878443532266
  | 1, 3 => 2838540824693345/2528878443532266
  | 2, 3 => 5286393062565395/2528878443532266
  | 3, 3 => 7736505307065245/2528878443532266
  | 1, 4 => 2939625263927945/2528878443532266
  | 2, 4 => 5371462645794995/2528878443532266
  | 3, 4 => 7818674289426845/2528878443532266
  | 4, 4 => 10268670509891975/2528878443532266
  | 1, 5 => 1649800231829876042185/1372004223402296756888
  | 2, 5 => 2969050900857949076585/1372004223402296756888
  | 3, 5 => 4288402767643500173385/1372004223402296756888
  | 4, 5 => 5615766109521889765225/1372004223402296756888
  | 5, 5 => 6944900210689482132425/1372004223402296756888
  | _, _ => 0

set_option maxHeartbeats 1000000 in
private lemma second_rows : Rows 3 (1/5) (24/25) (1/100) second := by
  intro i j hi hij hj
  have h₁ : 1 ≤ j := hi.trans hij
  interval_cases j <;> interval_cases i <;> norm_num [rate, service, second]

theorem second_values :
    reward 3 (1/5) (24/25) 1 (1/100) = 10268670509891975/2528878443532266 ∧
    gap 3 (1/5) (24/25) (1/100) = 422027533804455/421479740588711 := by
  have h : Rates (1/5) (24/25) (1/100) := by constructor <;> norm_num [mem_Icc]
  have eq (i j : ℕ) := rows_unique (i := i) (j := j) h (W_rows h 3) second_rows
  unfold reward gap
  rw [eq (i := 4) (j := 4) (by decide) le_rfl (by decide),
      eq (i := 3) (j := 3) (by decide) le_rfl (by decide)]
  norm_num [second]

/-- The strict reversal with both interior rewards, best-response signs and exact gain. -/
theorem reversal :
    let R := 81903465614420675/20170679070362178
    let S := 10268670509891975/2528878443532266
    R ∈ interval 3 (1/5) (24/25) 1 ∧ S ∈ interval 3 (1/5) (24/25) 1 ∧ R < S ∧
    Mixed 3 (1/5) (24/25) 1 R (1/200) ∧ Mixed 3 (1/5) (24/25) 1 S (1/100) ∧
    payoff (1/5) (24/25) 1 (1/100) S 3 - payoff (1/5) (24/25) 1 (1/200) R 3 =
      788389933644549243520/1416922097012398855910951362093 := by
  dsimp only
  have H (p : ℝ) := mixed_of_p (p := p) (m := 3) (by decide) (by norm_num : (0:ℝ) < 1/5)
    (by norm_num [mem_Ioo] : (24:ℝ)/25 ∈ Ioo (0:ℝ) 1) (by norm_num : (0:ℝ) < 1)
  have H₁ := H (p := 1/200) (by norm_num [mem_Ioo])
  have H₂ := H (p := 1/100) (by norm_num [mem_Ioo])
  rw [first_values.1] at H₁
  rw [second_values.1] at H₂
  refine ⟨H₁.1,H₂.1,by norm_num,H₁.2,H₂.2,?_⟩
  rw [H₂.2.eq_gap,H₁.2.eq_gap,first_values.2,second_values.2]
  norm_num

theorem counterexample : ¬ Paradox 3 (1/5) (24/25) 1 := by
  intro h
  obtain ⟨h₁,h₂,hrs,hp,ht,he⟩ := reversal
  have hh := h _ _ _ _ h₁ h₂ hrs hp ht
  linarith only [hh, he]

#print axioms reversal
#print axioms counterexample
end Three
end Feedback
end

noncomputable section
open Set Filter Topology

namespace Feedback.Three

/-! Complete test at m=3. The following coefficient polynomials in the
arrival rate a and failure probability r come from the six vertical
differences U(i,j)=W(i,j+1)-W(i,j). They are certified below by a
linear combination of the actual queue equations. -/
set_option maxHeartbeats 4000000

def n0 (a r : ℝ) : ℝ :=
  a^3*r^2 + a^2*(-r^3 + 2*r^2 + r) + a*(-2*r^4 + r^2 - r + 2) + r^7 - r^4 - r^3 + 1

def n1 (a r : ℝ) : ℝ :=
  a^2*(-3*r^2 + 3*r) + a*(r^4 + r^3 - 5*r^2 - 3*r + 6) + r^5 + 3*r^4 - 3*r^3 - 4*r^2 + 3

def n2 (a r : ℝ) : ℝ :=
  a*(3*r^2 - 8*r + 5) + 2*r^3 - r^2 - 4*r + 3

def d0 (a r : ℝ) : ℝ :=
  a^3*(1 - r^4) + a^2*(r^5 - 3*r^4 - r + 3) + a*(2*r^6 + r^5 - 3*r^4 - 2*r^2 - r + 3) - r^9 + r^7 + r^6 + r^5 - r^4 - r^3 - r^2 + 1

def d1 (a r : ℝ) : ℝ :=
  3*a^3 + a^2*(2*r^4 - r^3 - r^2 - 3*r + 9) + a*(-r^6 + 4*r^4 + r^3 - 9*r^2 - 4*r + 9) - 3*r^6 + 3*r^5 + 6*r^4 - 3*r^3 - 6*r^2 + 3

def d2 (a r : ℝ) : ℝ :=
  3*a^3 + a^2*(r^3 - r^2 - 3*r + 9) + a*(-2*r^4 + 7*r^3 - 8*r^2 - 6*r + 9) - 2*r^5 + 4*r^4 + 3*r^3 - 7*r^2 - r + 3

def d3 (a r : ℝ) : ℝ :=
  a^3 + a^2*(3 - r) + a*(3 - 3*r) + r^3 - r^2 - r + 1

def N (a r b : ℝ) : ℝ := n0 a r + b * n1 a r + b^2 * n2 a r
def D (a r b : ℝ) : ℝ := d0 a r + b * d1 a r + b^2 * d2 a r + b^3 * d3 a r

def criterion (a r : ℝ) : ℝ := n0 a r * d1 a r - n1 a r * d0 a r

def C1 (a r : ℝ) : ℝ := n0 a r * d2 a r - n2 a r * d0 a r
def C2 (a r : ℝ) : ℝ := n1 a r * d2 a r - n2 a r * d1 a r
variable {a r b c q p t μ : ℝ}

private lemma n0_pos (ha : 0 < a) (hr : 0 < r) (hr' : 0 < 1-r) : 0 < n0 a r := by
  rw [show n0 a r =
    (1 - r)^2 + 2*r*(1 - r)^2 + 3*r^2*(1 - r)^2 + 3*r^3*(1 - r)^2 +
    2*r^4*(1 - r)^2 + r^5*(1 - r)^2 + 2*a*(1 - r) + a*r*(1 - r) +
    2*a*r^2*(1 - r) + 2*a*r^3*(1 - r) + a^2*r + 2*a^2*r^2*(1 - r) +
    a^2*r^3 + a^3*r^2 by
      unfold n0
      ring]
  positivity

private lemma n1_pos (ha : 0 < a) (hr : 0 < r) (hr' : 0 < 1-r) : 0 < n1 a r := by
  rw [show n1 a r =
    3*(1 - r)^2 + 6*r*(1 - r)^2 + 5*r^2*(1 - r)^2 + r^3*(1 - r)^2 +
    6*a*(1 - r) + 3*a*r*(1 - r)^2 + a*r^2*(1 - r)^2 + 3*a^2*r*(1 - r) by
      unfold n1
      ring]
  positivity

private lemma n2_pos (ha : 0 < a) (hr : 0 < r) (hr' : 0 < 1-r) : 0 < n2 a r := by
  rw [show n2 a r =
    3*(1 - r)^2 + 2*r*(1 - r)^2 + 5*a*(1 - r)^2 + 2*a*r*(1 - r) by
      unfold n2
      ring]
  positivity

private lemma d0_pos (ha : 0 < a) (hr : 0 < r) (hr' : 0 < 1-r) : 0 < d0 a r := by
  rw [show d0 a r =
    (1 - r)^3 + 3*r*(1 - r)^3 + 5*r^2*(1 - r)^3 + 6*r^3*(1 - r)^3 +
    5*r^4*(1 - r)^3 + 3*r^5*(1 - r)^3 + r^6*(1 - r)^3 + 3*a*(1 - r)^2 +
    5*a*r*(1 - r)^2 + 5*a*r^2*(1 - r)^2 + 5*a*r^3*(1 - r)^2 + 2*a*r^4*(1 - r)^2 +
    3*a^2*(1 - r) + 2*a^2*r*(1 - r) + 2*a^2*r^2*(1 - r) + 2*a^2*r^3*(1 - r)^2 +
    a^2*r^4*(1 - r) + a^3*(1 - r) + a^3*r*(1 - r) + a^3*r^2*(1 - r) +
    a^3*r^3*(1 - r) by
      unfold d0
      ring]
  positivity

private lemma d1_pos (ha : 0 < a) (hr : 0 < r) (hr' : 0 < 1-r) : 0 < d1 a r := by
  rw [show d1 a r =
    3*(1 - r)^2 + 6*r*(1 - r)^3 + 9*r^2*(1 - r)^3 + 6*r^3*(1 - r)^3 +
    3*r^4*(1 - r)^2 + 9*a*(1 - r) + 5*a*r*(1 - r)^3 + 6*a*r^2*(1 - r)^3 +
    4*a*r^3*(1 - r)^3 + 3*a*r^4*(1 - r)^2 + 9*a^2*(1 - r) + 6*a^2*r*(1 - r) +
    5*a^2*r^2*(1 - r) + 4*a^2*r^3 + 2*a^2*r^4 + 3*a^3 by
      unfold d1
      ring]
  positivity

private lemma d2_pos (ha : 0 < a) (hr : 0 < r) (hr' : 0 < 1-r) : 0 < d2 a r := by
  rw [show d2 a r =
    3*(1 - r)^2 + 5*r*(1 - r)^3 + 5*r^2*(1 - r)^3 + 3*r^3*(1 - r)^2 +
    9*a*(1 - r) + 3*a*r*(1 - r)^3 + a*r^2*(1 - r)^2 + 9*a^2*(1 - r) +
    6*a^2*r*(1 - r) + 5*a^2*r^2 + a^2*r^3 + 3*a^3 by
      unfold d2
      ring]
  positivity

private lemma d3_pos (ha : 0 < a) (hr : 0 < r) (hr' : 0 < 1-r) : 0 < d3 a r := by
  rw [show d3 a r =
    (1 - r)^2 + r*(1 - r)^2 + 3*a*(1 - r) + 3*a^2*(1 - r) +
    2*a^2*r + a^3 by
      unfold d3
      ring]
  positivity

private lemma C1_pos (ha : 0 < a) (hr : 0 < r) (hr' : 0 < 1-r) : 0 < C1 a r := by
  rw [show C1 a r =
    3*r*(1 - r)^4 + 9*r^2*(1 - r)^4 + 15*r^3*(1 - r)^4 + 18*r^4*(1 - r)^4 +
    15*r^5*(1 - r)^4 + 9*r^6*(1 - r)^4 + 3*r^7*(1 - r)^4 + a*(1 - r)^3 +
    15*a*r*(1 - r)^3 + 31*a*r^2*(1 - r)^3 + 41*a*r^3*(1 - r)^3 + 41*a*r^4*(1 - r)^3 +
    21*a*r^5*(1 - r)^3 + 3*a*r^6*(1 - r)^4 + a*r^7*(1 - r)^4 + 3*a^2*(1 - r)^2 +
    29*a^2*r*(1 - r)^2 + 50*a^2*r^2*(1 - r)^2 + 47*a^2*r^3*(1 - r)^2 + 23*a^2*r^4*(1 - r)^3 +
    20*a^2*r^5*(1 - r)^3 + 16*a^2*r^6*(1 - r)^2 + a^2*r^7*(1 - r)^2 + a^2*r^8*(1 - r)^2 +
    3*a^3*(1 - r) + 30*a^3*r*(1 - r) + 39*a^3*r^2*(1 - r)^2 + 46*a^3*r^3*(1 - r)^2 +
    38*a^3*r^4*(1 - r)^2 + 27*a^3*r^5*(1 - r) + a^4 + 14*a^4*r*(1 - r) +
    38*a^4*r^2*(1 - r) + 16*a^4*r^3*(1 - r) + 9*a^4*r^4 + 2*a^4*r^5 +
    3*a^5*r + 15*a^5*r^2*(1 - r) + 9*a^5*r^3*(1 - r) + 8*a^5*r^4 +
    a^5*r^5 + 3*a^6*r^2 by
      unfold C1 n0 d2 n2 d0
      ring]
  positivity

private lemma C2_pos (ha : 0 < a) (hr : 0 < r) (hr' : 0 < 1-r) : 0 < C2 a r := by
  rw [show C2 a r =
    9*r*(1 - r)^4 + 24*r^2*(1 - r)^4 + 25*r^3*(1 - r)^4 + 8*r^4*(1 - r)^5 +
    4*r^5*(1 - r)^5 + 2*r^6*(1 - r)^4 + 3*a*(1 - r)^3 + 48*a*r*(1 - r)^3 +
    62*a*r^2*(1 - r)^3 + 16*a*r^3*(1 - r)^4 + 4*a*r^4*(1 - r)^5 + 3*a*r^5*(1 - r)^4 +
    a*r^6*(1 - r)^3 + 9*a^2*(1 - r)^2 + 92*a^2*r*(1 - r)^3 + 127*a^2*r^2*(1 - r)^3 +
    93*a^2*r^3*(1 - r)^3 + 80*a^2*r^4*(1 - r)^2 + 5*a^2*r^5*(1 - r)^2 + 2*a^2*r^6*(1 - r)^2 +
    9*a^3*(1 - r) + 90*a^3*r*(1 - r)^2 + 38*a^3*r^2*(1 - r)^2 + 4*a^3*r^3*(1 - r) +
    13*a^3*r^4*(1 - r)^2 + 12*a^3*r^5*(1 - r)^2 + 11*a^3*r^6*(1 - r) + 3*a^4*(1 - r) +
    45*a^4*r*(1 - r)^2 + 30*a^4*r^2*(1 - r)^2 + 24*a^4*r^3*(1 - r) + 3*a^4*r^4*(1 - r) +
    9*a^5*r*(1 - r) by
      unfold C2 n1 d2 n2 d1
      ring]
  positivity

private lemma eliminate (a r b x y z u v w : ℝ)
    (e₁ : (1+a)*x - a*y - r^2*x - r*a*z = r)
    (e₂ : (1+a)*y - b*u - r^2*z - r*b*w = r)
    (e₃ : (1+a)*z - b*v - (1-r)*x - r*y = 0)
    (e₄ : (1+b)*u - r^2*w = r)
    (e₅ : (1+b)*v - (1-r)*y - r*u = 0)
    (e₆ : (1+b)*w - (1-r)*z - r*v = 0) :
    D a r b * w = r * N a r b := by
  unfold D N n0 n1 n2 d0 d1 d2 d3
  linear_combination
    (a*r^2 - 2*a*r + a + b^2*(a*r^2 - 2*a*r + a + r^2 - 2*r + 1) + b*(2*a*r^2 - 4*a*r + 2*a + r^5 - 2*r^4 + r^3 + 2*r^2 - 4*r + 2) + r^5 - 2*r^4 + r^3 + r^2 - 2*r + 1) * e₁ +
    (-a^2*r^2 + a^2*r + a*r^3 - 3*a*r^2 + a*r + a + b^2*(a*r^2 - 3*a*r + 2*a + r^3 - r^2 - r + 1) + b*(-a^2*r^2 + a^2*r + a*r^3 - 2*a*r^2 - 2*a*r + 3*a + 2*r^4 - r^3 - 3*r^2 + r + 1) + 2*r^4 - 2*r^3 - 2*r^2 + 2*r) * e₂ +
    (-a^2*r + a^2 - a*r^4 + 2*a*r^3 - a*r^2 - 2*a*r + 2*a + b^2*(-a^2*r + a^2 + a*r^3 - a*r^2 - 2*a*r + 2*a + r^3 - r^2 - r + 1) + b*(-2*a^2*r + 2*a^2 - a*r^4 + 3*a*r^3 - 2*a*r^2 - 4*a*r + 4*a + r^6 - r^5 - r^4 + 3*r^3 - 2*r^2 - 2*r + 2) + r^6 - r^5 - r^4 + 2*r^3 - r^2 - r + 1) * e₃ +
    (a^3*r^2 - a^2*r^3 + 3*a^2*r^2 - 2*a*r^4 - a*r^3 + 3*a*r^2 + b^2*(a*r^2 - 3*a*r + 2*a + r^3 - r^2 - r + 1) + b*(-2*a^2*r^2 + 2*a^2*r + a*r^4 - 5*a*r^2 + 3*a*r + a + 3*r^4 - 3*r^3 - 3*r^2 + 3*r) + r^7 - r^5 - r^4 + r^2) * e₄ +
    (a^3*r - a^2*r^2 + 3*a^2*r - 2*a*r^3 - a*r^2 + 3*a*r + b^2*(-a^2*r + a^2 + a*r^3 - a*r^2 - 2*a*r + 2*a + r^3 - r^2 - r + 1) + b*(a^3*r - a^2*r^2 + 2*a^2*r + a^2 - a*r^3 - 2*a*r^2 + a*r + 2*a + r^6 - r^4 - r^2 + 1) + r^6 - r^4 - r^3 + r) * e₅ +
    (a^3 - a^2*r + 3*a^2 - 2*a*r^2 - a*r + 3*a + b^2*(a^3 - a^2*r + 3*a^2 + a*r^3 - 3*a*r^2 - a*r + 3*a + r^4 - 2*r^2 + 1) + b*(2*a^3 - 2*a^2*r + 6*a^2 + a*r^3 - 5*a*r^2 - 2*a*r + 6*a + r^5 + r^4 - r^3 - 3*r^2 + 2) + r^5 - r^3 - r^2 + 1) * e₆

private lemma final_pos (ha : 0 < a) (hr : 0 < r) (hr' : 0 < 1-r) :
    0 < criterion a r + a * C1 a r := by
  rw [show criterion a r + a * C1 a r =
    r^2*(1 - r)^4 + 4*r^3*(1 - r)^4 + 9*r^4*(1 - r)^4 + 14*r^5*(1 - r)^4 +
    16*r^6*(1 - r)^4 + 14*r^7*(1 - r)^4 + 9*r^8*(1 - r)^4 + 4*r^9*(1 - r)^4 +
    r^10*(1 - r)^4 + 2*a*r*(1 - r)^3 + 14*a*r^2*(1 - r)^3 + 32*a*r^3*(1 - r)^3 +
    44*a*r^4*(1 - r)^3 + 38*a*r^5*(1 - r)^3 + 19*a*r^6*(1 - r)^3 + 4*a*r^7*(1 - r)^4 +
    2*a*r^8*(1 - r)^4 + a*r^9*(1 - r)^3 + a^2*(1 - r)^2 + 12*a^2*r*(1 - r)^2 +
    51*a^2*r^2*(1 - r)^2 + 64*a^2*r^3*(1 - r)^2 + 37*a^2*r^4*(1 - r)^3 + 37*a^2*r^5*(1 - r)^3 +
    23*a^2*r^6*(1 - r)^3 + 19*a^2*r^7*(1 - r)^2 + 3*a^3*(1-r) + 26*a^3*r*(1-r) +
    76*a^3*r^2*(1 - r)^2 + 93*a^3*r^3*(1 - r)^2 + 63*a^3*r^4*(1 - r)^2 + 40*a^3*r^5*(1 - r)^2 +
    31*a^3*r^6*(1-r) + 2*a^3*r^7*(1 - r)^2 + a^3*r^8*(1 - r)^2 + 3*a^4 +
    27*a^4*r*(1-r) + 80*a^4*r^2*(1-r) + 24*a^4*r^3*(1 - r)^2 + 23*a^4*r^4*(1-r) +
    4*a^4*r^5 + 3*a^4*r^6 + 2*a^4*r^7 + a^5 +
    14*a^5*r + 42*a^5*r^2*(1-r) + 14*a^5*r^3*(1-r) + 6*a^5*r^4 +
    4*a^5*r^5*(1-r) + 3*a^5*r^6 + 3*a^6*r + 18*a^6*r^2*(1-r) +
    12*a^6*r^3*(1-r) + 11*a^6*r^4 + a^6*r^5 + 3*a^7*r^2 by
      unfold criterion C1 n0 d1 n1 d0 d2 n2
      ring]
  positivity


private lemma D_pos (ha : 0 < a) (hr : 0 < r) (hr' : 0 < 1-r) (hb : 0 ≤ b) :
    0 < D a r b := by
  have := d0_pos ha hr hr'
  have := d1_pos ha hr hr'
  have := d2_pos ha hr hr'
  have := d3_pos ha hr hr'
  unfold D
  positivity

theorem gap_formula (ha : 0 < a) (hq : q ∈ Ioo (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    gap 3 a q p = 1 + (1-q)^2 * (N a (1-q) (a*p) / D a (1-q) (a*p)) := by
  let w := W 3 a q p
  let r := 1-q
  have H := W_rows (show Rates a q p from ⟨ha.le,hq.1,hq.2.le,hp⟩) 3
  have h11 := H 1 1 (by decide) (by decide) (by decide)
  have h12 := H 1 2 (by decide) (by decide) (by decide)
  have h22 := H 2 2 (by decide) (by decide) (by decide)
  have h13 := H 1 3 (by decide) (by decide) (by decide)
  have h23 := H 2 3 (by decide) (by decide) (by decide)
  have h33 := H 3 3 (by decide) (by decide) (by decide)
  have h14 := H 1 4 (by decide) (by decide) (by decide)
  have h24 := H 2 4 (by decide) (by decide) (by decide)
  have h34 := H 3 4 (by decide) (by decide) (by decide)
  have h44 := H 4 4 (by decide) (by decide) (by decide)
  norm_num [rate,service] at h11 h12 h22 h13 h23 h33 h14 h24 h34 h44
  have e : D a r (a*p) * (w 3 4 - w 3 3) = r * N a r (a*p) := by
    apply eliminate a r (a*p) (w 1 2-w 1 1) (w 1 3-w 1 2) (w 2 3-w 2 2)
      (w 1 4-w 1 3) (w 2 4-w 2 3)
    all_goals dsimp only [w,r]
    · linear_combination h12 - h11 + (1-q)*h22
    · linear_combination h13 - h12 + (1-q)*h33
    · linear_combination h23 - h22
    · linear_combination h14 - h13 + (1-q)*h44
    · linear_combination h24 - h23
    · linear_combination h34 - h33
  have hd := D_pos ha (sub_pos.mpr hq.2) (by linarith [hq.1]) (mul_nonneg ha.le hp.1)
  have hg : gap 3 a q p = 1 + r*(w 3 4-w 3 3) := by
    dsimp [gap,r,w]
    linear_combination h44
  rw [hg, show w 3 4 - w 3 3 = r * N a r (a*p) / D a r (a*p) from
    (eq_div_iff hd.ne').mpr ((mul_comm _ _).trans e)]
  dsimp only [r]
  ring

/-- Signed secant numerator, with its factor c-b removed. -/
def F (a r b c : ℝ) : ℝ :=
  criterion a r + C1 a r * (b+c) + C2 a r * b*c +
    d3 a r * (n0 a r * (b^2+b*c+c^2) + n1 a r * b*c*(b+c) + n2 a r * b^2*c^2)

lemma secant_identity (a r b c : ℝ) :
    N a r b * D a r c - N a r c * D a r b = (c-b) * F a r b c := by
  unfold N D F criterion C1 C2
  ring

theorem signed_gap (ha : 0 < a) (hq : q ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hpt : p < t) :
    ∃ k : ℝ, 0 < k ∧ gap 3 a q p - gap 3 a q t = k * F a (1-q) (a*p) (a*t) := by
  have hr := sub_pos.mpr hq.2
  have hr' : 0 < 1-(1-q) := by linarith [hq.1]
  have db := D_pos ha hr hr' (mul_nonneg ha.le hp.1)
  have dc := D_pos ha hr hr' (mul_nonneg ha.le ht.1)
  have hbc := sub_pos.mpr (mul_lt_mul_of_pos_left hpt ha)
  refine ⟨(1-q)^2*(a*t-a*p)/(D a (1-q) (a*p)*D a (1-q) (a*t)), by positivity, ?_⟩
  rw [gap_formula ha hq hp, gap_formula ha hq ht]
  field_simp
  linear_combination (1-q)^2 * secant_identity a (1-q) (a*p) (a*t)

lemma F_strict (ha : 0 < a) (hr : 0 < r) (hr' : 0 < 1-r)
    {u v : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : b ≤ u) (hv : c ≤ v)
    (hl : b+c < u+v) : F a r b c < F a r u v := by
  have := n0_pos ha hr hr'
  have := n1_pos ha hr hr'
  have := n2_pos ha hr hr'
  have := C1_pos ha hr hr'
  have := C2_pos ha hr hr'
  have := d3_pos ha hr hr'
  have := hb.trans hu
  have := hc.trans hv
  unfold F
  apply add_lt_add_of_lt_of_le
  · apply add_lt_add_of_lt_of_le
    · exact add_lt_add_left (mul_lt_mul_of_pos_left hl (C1_pos ha hr hr')) _
    · gcongr
  · gcongr

/-- A negative test means an interior maximum, with strict increase before
it and strict decrease after it. The endpoints are included by continuity. -/
theorem turning_point (ha : 0 < a) (hq : q ∈ Ioo (0:ℝ) 1)
    (hneg : criterion a (1-q) < 0) :
    ∃ u ∈ Ioo (0:ℝ) 1, F a (1-q) (a*u) (a*u) = 0 ∧
      StrictMonoOn (gap 3 a q) (Icc 0 u) ∧ StrictAntiOn (gap 3 a q) (Icc u 1) := by
  have hr := sub_pos.mpr hq.2
  have hr' : 0 < 1-(1-q) := by linarith [hq.1]
  let f := fun u => F a (1-q) (a*u) (a*u)
  have hc : ContinuousOn f (Icc (0:ℝ) 1) := by unfold f F; fun_prop
  have h0 : f 0 < 0 := by simpa [f,F] using hneg
  have h1 : 0 < f 1 := by
    have he : 0 < F a (1-q) 0 a := by
      have hm := mul_pos (d3_pos ha hr hr') (mul_pos (n0_pos ha hr hr') (pow_pos ha 2))
      have hn := final_pos ha hr hr'
      simp only [F, zero_add, zero_mul, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
      linarith only [hm,hn]
    dsimp only [f]
    rw [mul_one]
    exact he.trans (F_strict ha hr hr' le_rfl ha.le ha.le le_rfl (by linarith))
  obtain ⟨u,hu,hu0⟩ := intermediate_value_Icc zero_le_one hc (show (0:ℝ) ∈ Icc (f 0) (f 1)
    from ⟨h0.le,h1.le⟩)
  have hu' : u ∈ Ioo (0:ℝ) 1 := by
    constructor
    · exact lt_of_le_of_ne hu.1 (by rintro rfl; exact h0.ne hu0)
    · exact lt_of_le_of_ne hu.2 (by rintro rfl; exact h1.ne hu0.symm)
  refine ⟨u,hu',hu0,?_,?_⟩
  · intro x hx y hy hxy
    have hx' := mul_le_mul_of_nonneg_left hx.2 ha.le
    have hy' := mul_le_mul_of_nonneg_left hy.2 ha.le
    have hl := mul_lt_mul_of_pos_left hxy ha
    have he := F_strict ha hr hr' (mul_nonneg ha.le hx.1) (mul_nonneg ha.le hy.1) hx' hy'
      (by linarith only [hl,hy'])
    rw [show F a (1-q) (a*u) (a*u) = 0 from hu0] at he
    obtain ⟨k,hk,hg⟩ := signed_gap ha hq (show x ∈ Icc (0:ℝ) 1 from ⟨hx.1,hx.2.trans hu.2⟩)
      ⟨hy.1,hy.2.trans hu.2⟩ hxy
    exact sub_neg.mp (hg.trans_lt (mul_neg_of_pos_of_neg hk he))
  · intro x hx y hy hxy
    have hx' := mul_le_mul_of_nonneg_left hx.1 ha.le
    have hy' := mul_le_mul_of_nonneg_left hy.1 ha.le
    have hl := mul_lt_mul_of_pos_left hxy ha
    have he := F_strict ha hr hr' (mul_nonneg ha.le hu.1) (mul_nonneg ha.le hu.1) hx' hy'
      (by linarith only [hl,hx'])
    rw [show F a (1-q) (a*u) (a*u) = 0 from hu0] at he
    obtain ⟨k,hk,hg⟩ := signed_gap ha hq (show x ∈ Icc (0:ℝ) 1 from ⟨hu.1.trans hx.1,hx.2⟩)
      ⟨hu.1.trans hy.1,hy.2⟩ hxy
    exact sub_pos.mp (hg.symm ▸ mul_pos hk he)

/-- A necessary and sufficient test, for every choice of queue parameters. -/
theorem classification (ha : 0 < a) (hq : q ∈ Ioo (0:ℝ) 1) (hμ : 0 < μ) :
    Paradox 3 a q μ ↔ 0 ≤ criterion a (1-q) := by
  rw [paradox_iff (by decide) ha hq hμ]
  constructor
  · intro h
    by_contra! hn
    obtain ⟨u,hu,_,hi,_⟩ := turning_point ha hq hn
    obtain ⟨x,hx,hxu⟩ := exists_between hu.1
    exact (h ⟨hx,hxu.trans hu.2⟩ hu hxu).asymm (hi ⟨hx.le,hxu.le⟩ ⟨hu.1.le,le_rfl⟩ hxu)
  · intro h x hx y hy hxy
    have hs := F_strict ha (sub_pos.mpr hq.2) (by linarith [hq.1])
      (le_refl 0) (le_refl 0) (mul_pos ha hx.1).le (mul_pos ha hy.1).le
      (by linarith only [mul_pos ha hx.1, mul_pos ha hy.1])
    have h0 : 0 ≤ F a (1-q) 0 0 := by simpa [F] using h
    obtain ⟨k,hk,hg⟩ := signed_gap ha hq (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy
    exact sub_pos.mp (hg.symm ▸ mul_pos hk (h0.trans_lt hs))

#print axioms gap_formula
#print axioms signed_gap
#print axioms turning_point
#print axioms classification
end Feedback.Three
end

noncomputable section
open Set Filter Topology
namespace Feedback.General

/-! Discrepancy equations. Indices are position i and distance d = m-j.
An operator evaluated at (i,d) gives the equation for position i+1.
At i=0 in a table we supply boundary data. -/

variable {m i d : ℕ} {a r k : ℝ}

def L (a : ℝ) (X : Table) (i d : ℕ) : ℝ :=
  (if d = 0 then 1 else 1+a) * X (i+1) d - X i (d+1) -
  (if 2 ≤ d then a * X (i+1) (d-1) else 0)

def M (X : Table) (i d : ℕ) : ℝ :=
  if d = 0 then -X (i+1) 0 else if d = 1 then X (i+1) 0 else 0

def S (m : ℕ) (a : ℝ) (X : Table) (i d : ℕ) : ℝ :=
  X i d - X i (d+1) + (if i = 0 ∧ 2 ≤ d then a * X (m-d+1) (d-1) else 0)

def J (m : ℕ) (X : Table) (i d : ℕ) : ℝ :=
  if i = 0 ∧ d = 1 then X m 0 else 0

def T (m : ℕ) (a k r : ℝ) (X : Table) (i d : ℕ) : ℝ :=
  S m a X i d + r * ((if i = 0 then X (m-d) d else 0) +
    k * (M X i d + r * J m X i d))

def B (m : ℕ) (r : ℝ) (X : Table) (i d : ℕ) : ℝ := M X i d + r * J m X i d

/-- Forward substitution for L. -/
def solve (a c : ℝ) (f : Table) : Table
  | 0, _ => c
  | i+1, d =>
    (f i d + solve a c f i (d+1) +
      (if 2 ≤ d then a * solve a c f (i+1) (d-1) else 0)) /
        (if d = 0 then 1 else 1+a)
termination_by i d => (i,d)
decreasing_by all_goals decreasing_tactic

lemma solve_zero (a c : ℝ) (f : Table) (d : ℕ) : solve a c f 0 d = c := by
  rw [solve]

lemma L_solve (ha : 0 ≤ a) (c : ℝ) (f : Table) (i d : ℕ) :
    L a (solve a c f) i d = f i d := by
  unfold L
  conv => lhs; lhs; lhs; rhs; rw [solve]
  rw [mul_div_cancel₀ _ (show (if d = 0 then (1:ℝ) else 1+a) ≠ 0 by split <;> positivity)]
  ring

def X (a : ℝ) : Table := solve a 1 0
def Y (a : ℝ) : Table := solve a 0 (M (X a))
def P (m : ℕ) (a : ℝ) : Table := solve a 0 (S m a (X a))
def Q (m : ℕ) (a : ℝ) : Table := solve a 0
  (fun i d => S m a (Y a) i d + M (P m a) i d + J m (X a) i d)

lemma LX (ha : 0 ≤ a) (i d : ℕ) : L a (X a) i d = 0 := L_solve ha 1 0 i d
lemma LY (ha : 0 ≤ a) (i d : ℕ) : L a (Y a) i d = M (X a) i d := L_solve ha _ _ i d
lemma LP (ha : 0 ≤ a) (m i d : ℕ) : L a (P m a) i d = S m a (X a) i d :=
  L_solve ha _ _ i d
lemma LQ (ha : 0 ≤ a) (m i d : ℕ) : L a (Q m a) i d =
    S m a (Y a) i d + M (P m a) i d + J m (X a) i d := L_solve ha _ _ i d

@[simp] lemma X0 (a : ℝ) (d : ℕ) : X a 0 d = 1 := solve_zero _ _ _ _
@[simp] lemma Y0 (a : ℝ) (d : ℕ) : Y a 0 d = 0 := solve_zero _ _ _ _
@[simp] lemma P0 (m : ℕ) (a : ℝ) (d : ℕ) : P m a 0 d = 0 := solve_zero _ _ _ _
@[simp] lemma Q0 (m : ℕ) (a : ℝ) (d : ℕ) : Q m a 0 d = 0 := solve_zero _ _ _ _

lemma Xedge (ha : 0 ≤ a) (i : ℕ) : X a (i+1) 0 = X a i 1 := by
  simpa [L,sub_eq_zero] using LX ha i 0

lemma Xone (ha : 0 ≤ a) (i : ℕ) : (1+a)*X a (i+1) 1 = X a i 2 := by
  simpa [L,sub_eq_zero] using LX ha i 1

lemma Xmore (ha : 0 ≤ a) (i d : ℕ) :
    (1+a)*X a (i+1) (d+2) = X a i (d+3) + a * X a (i+1) (d+1) := by
  have h := LX ha i (d+2)
  simp [L] at h
  linarith

/-- At failure probability zero the first variation in admission cancels. -/
lemma Ydiff (ha : 0 ≤ a) (i d : ℕ) :
    Y a (i+1) (d+1) = X a (i+1) (d+1) - (if d = 0 then 0 else X a (i+1) d) := by
  induction i using Nat.strong_induction_on generalizing d with
  | h i ih =>
    have hprev (k : ℕ) : Y a i (k+2) = X a i (k+2) - X a i (k+1) := by
      cases i with
      | zero => simp
      | succ j => simpa using ih j (by omega) (k+1)
    induction d with
    | zero =>
      have e := LY ha i 1
      simp [L,M,hprev 0] at e
      simp
      apply mul_left_cancel₀ (show 1+a ≠ 0 by positivity)
      linarith only [e,Xedge ha i,Xone ha i]
    | succ d hd =>
      have e := LY ha i (d+2)
      simp [L,M,hprev (d+1)] at e
      simp only [Nat.succ_ne_zero, if_false]
      apply mul_left_cancel₀ (show 1+a ≠ 0 by positivity)
      cases d with
      | zero =>
        simp at hd
        rw [hd] at e
        linarith only [e,Xone ha i,Xmore ha i 0]
      | succ d =>
        simp only [Nat.succ_ne_zero,if_false] at hd
        rw [hd] at e
        linarith only [e,Xmore ha i d,Xmore ha i (d+1)]

lemma Yone (ha : 0 ≤ a) (i : ℕ) : Y a (i+1) 1 = X a (i+1) 1 := by
  simpa using Ydiff ha i 0

lemma Yedge (ha : 0 ≤ a) (i : ℕ) : Y a (i+2) 0 = 0 := by
  have e := LY ha (i+1) 0
  simp [L,M,Yone ha, Xedge ha] at e
  linarith

def K (m : ℕ) (a : ℝ) (i d : ℕ) : ℝ :=
  Q m a i d - P m a i d + (if 2 ≤ d then P m a i (d-1) else 0) - Y a (i-1) d

@[simp] lemma K0 (m : ℕ) (a : ℝ) (d : ℕ) : K m a 0 d = 0 := by simp [K]

lemma Qedge (ha : 0 ≤ a) (n : ℕ) :
    Q (n+3) a (n+3) 0 = K (n+3) a (n+2) 1 := by
  have e := LQ ha (n+3) (n+2) 0
  have f := LP ha (n+3) (n+2) 0
  simp [L,S,M,J,Yedge ha,Yone ha,Xedge ha] at e f
  simp [K,Yone ha]
  linarith only [e,f]

lemma Kone (ha : 0 ≤ a) (m i : ℕ) :
    (1+a)*K m a (i+1) 1 = K m a i 2 + if i = 0 then X a m 0 else 0 := by
  have e := LQ ha m i 1
  have f := LP ha m i 1
  have g := LP ha m i 0
  cases i with
  | zero =>
    simp [L,S,M,J,-mul_eq_zero] at e f g
    simp [K]
    linarith only [e,f,g]
  | succ i =>
    have j := LY ha i 1
    have y := Ydiff ha i 1
    simp [L,S,M,J] at e f g j y
    simp [K]
    linarith only [e,f,g,j,y,Yone ha i]

lemma Kmore (ha : 0 ≤ a) (m i d : ℕ) (hd : i+d+3 ≤ m) :
    (1+a)*K m a (i+1) (d+2) = K m a i (d+3) + a*K m a (i+1) (d+1) +
      (if i = 0 ∧ 1 ≤ d then a*(X a (m-d) d - X a (m-d-1) d) else 0) := by
  have e := LQ ha m i (d+2)
  have f := LP ha m i (d+2)
  have g := LP ha m i (d+1)
  cases i with
  | zero =>
    have he : m-(d+2)+1 = (m-d-2)+1 := by omega
    have hg : m-(d+1)+1 = m-d := by omega
    simp [L,S,M,J,he,hg] at e f g
    cases d with
    | zero =>
      simp [Yone ha,-mul_eq_zero] at e f g
      simp [K]
      linarith only [e,f,g]
    | succ d =>
      have v := Ydiff ha (m-(d+1)-2) (d+1)
      have z : m - (d+1) - 2 + 1 = m - (d+1) - 1 := by omega
      simp only [Nat.succ_ne_zero,if_false,z] at v
      simp [z,v] at e f g
      simp [K]
      linarith only [e,f,g,congrArg (fun u => a*u) v]
  | succ i =>
    have j := LY ha i (d+2)
    have y := Ydiff ha i (d+1)
    have z := Ydiff ha i (d+2)
    simp [L,S,M,J] at e f g j y z
    cases d with
    | zero =>
      simp at g
      simp [K]
      linarith only [e,f,g,j,y,z]
    | succ d =>
      simp at g
      simp [K]
      linarith only [e,f,g,j,y,z]

/-! Sign of the mixed coefficient. Scale out the small arrival rate
before taking its limit. There is no need to count ballot paths. -/

local notation "Z" => 𝓝[>] (0:ℝ)

lemma x_limit (i d : ℕ) : Tendsto (fun a => X a i d) Z (𝓝 1) := by
  induction i generalizing d with
  | zero => simp
  | succ i ih =>
    induction d using Nat.strong_induction_on with
    | h d prev =>
      have h0 : Tendsto (fun a : ℝ => a) Z (𝓝 0) := nhdsWithin_le_nhds
      by_cases e : d = 0
      · subst d
        exact (ih 1).congr' (eventually_mem_nhdsWithin.mono fun a ha => (Xedge (le_of_lt ha) i).symm)
      by_cases e' : d = 1
      · subst d
        have he := (ih 2).div (h0.const_add 1) (by norm_num)
        rw [add_zero,div_one] at he
        apply he.congr'
        filter_upwards [self_mem_nhdsWithin] with a ha
        change 0 < (a:ℝ) at ha
        exact (div_eq_iff (by positivity : 1+a ≠ 0)).2 ((Xone ha.le i).symm.trans (mul_comm _ _))
      obtain ⟨j,rfl⟩ : ∃ j, d = j+2 := ⟨d-2,by omega⟩
      have he := ((ih (j+3)).add (h0.mul (prev (j+1) (by omega)))).div
        (h0.const_add 1) (by norm_num)
      norm_num at he
      apply he.congr'
      filter_upwards [self_mem_nhdsWithin] with a ha
      change 0 < (a:ℝ) at ha
      exact (div_eq_iff (by positivity : 1+a ≠ 0)).2 ((Xmore ha.le i j).symm.trans (mul_comm _ _))

def loss (i d : ℕ) (a : ℝ) := (X a i (d+1) - X a (i+1) (d+1)) / a^(i+d+1)

lemma loss_rec (ha : 0 < a) (i d : ℕ) :
    loss i d a = ((if i = 0 then (if d = 0 then 1 else 0) else loss (i-1) (d+1) a) +
      (if d = 0 then 0 else loss i (d-1) a)) / (1+a) := by
  have h := ha.le
  cases i <;> cases d
  · simp [loss]
    have he := Xone h 0
    simp at he
    field_simp
    linarith
  · rename_i d
    simp [loss,pow_succ]
    have he := Xmore h 0 d
    simp at he
    field_simp
    linear_combination -(a^d*a)*he
  · rename_i i
    simp [loss, Nat.add_assoc]
    field_simp
    linear_combination a^(i+2) * (Xone h i - Xone h (i+1))
  · rename_i i d
    simp only [loss,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    let n := i+d+2
    rw [show i+1+(d+1)+1 = n+1 by omega, show i+(d+1+1)+1 = n+1 by omega,
      show i+1+d+1 = n by omega,pow_succ]
    apply (eq_div_iff (by positivity : 1+a ≠ 0)).mpr
    rw [div_mul_eq_mul_div, ← mul_div_mul_right _ (a^n) ha.ne', ← add_div]
    apply congrArg (fun t => t / (a^n * a))
    linarith only [Xmore h i d,Xmore h (i+1) d]

lemma loss_limit (i d : ℕ) : ∃ c, Tendsto (loss i d) Z (𝓝 c) := by
  induction i using Nat.strong_induction_on generalizing d with
  | h i prev =>
    induction d using Nat.strong_induction_on with
    | h d prev' =>
      have h1 : ∃ c, Tendsto (fun a => if i = 0 then (if d = 0 then 1 else 0)
          else loss (i-1) (d+1) a) Z (𝓝 c) := by
        by_cases h : i = 0
        · simp only [if_pos h]; exact ⟨_, tendsto_const_nhds⟩
        · simp only [if_neg h]; exact prev (i-1) (by omega) (d+1)
      have h2 : ∃ c, Tendsto (fun a => if d = 0 then 0 else loss i (d-1) a) Z (𝓝 c) := by
        by_cases h : d = 0
        · simp only [if_pos h]; exact ⟨_, tendsto_const_nhds⟩
        · simp only [if_neg h]; exact prev' (d-1) (by omega)
      obtain ⟨_,h₁⟩ := h1
      obtain ⟨_,h₂⟩ := h2
      have h0 : Tendsto (fun a : ℝ => a) Z (𝓝 0) := nhdsWithin_le_nhds
      refine ⟨_, ((h₁.add h₂).div (h0.const_add 1) (by norm_num)).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact (loss_rec ha i d).symm

def scaled (m i d : ℕ) (a : ℝ) := K m a (i+1) (d+1) / a^(i+d)

/-- Boundary sources away from (1,1) have two more powers of a
than the principal term at the last diagonal state. -/
def correction (m d : ℕ) (a : ℝ) : ℝ :=
  if d = 0 then 0 else -a^(m-d-1) * loss (m-d-1) (d-1) a

lemma correction_limit (hd : d+3 ≤ m) : Tendsto (correction m d) Z (𝓝 0) := by
  unfold correction
  by_cases h : d = 0
  · simp [correction,h]
  obtain ⟨c,hc⟩ := loss_limit (m-d-1) (d-1)
  have h0 : Tendsto (fun a : ℝ => a) Z (𝓝 0) := nhdsWithin_le_nhds
  simpa [correction,h,zero_pow (show m-d-1 ≠ 0 by omega)] using
    (h0.pow (m-d-1)).neg.mul hc

lemma scaled_start (ha : 0 < a) (hd : d+3 ≤ m) :
    scaled m 0 (d+1) a = (scaled m 0 d a + correction m d a)/(1+a) := by
  have he := Kmore ha.le m 0 d (by omega)
  simp only [Nat.zero_add,true_and] at he
  cases d with
  | zero =>
    simp [scaled,correction]
    simp at he
    field_simp
    linarith
  | succ d =>
    have hp : m-(d+1)-1+d+1 = m-1 := by omega
    have hk : (m-1) = m-(d+1)-1 + (d+1) := by omega
    have hc : correction m (d+1) a =
        (X a (m-(d+1)) (d+1) - X a (m-(d+1)-1) (d+1))/a^(d+1) := by
      simp only [correction, Nat.succ_ne_zero, if_false,loss,Nat.add_sub_cancel,hp,
        show m-(d+1)-1+1 = m-(d+1) by omega,hk,pow_add]
      field_simp
      ring
    rw [hc]
    simp [scaled]
    simp at he
    rw [← add_div, pow_succ a (d+1), eq_div_iff (by positivity : 1+a ≠ 0),
      div_mul_eq_mul_div, ← mul_div_mul_right _ (a^(d+1)) ha.ne']
    apply congrArg (fun t => t / (a^(d+1) * a))
    linarith

lemma scaled_limit (m i d : ℕ) (hd : i+d+2 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (scaled m i d) Z (𝓝 c) := by
  have h0 : Tendsto (fun a : ℝ => a) Z (𝓝 0) := nhdsWithin_le_nhds
  have dv : Tendsto (fun a : ℝ => 1+a) Z (𝓝 1) := by simpa using h0.const_add 1
  induction i generalizing d with
  | zero =>
    induction d with
    | zero =>
      refine ⟨1, by norm_num, ?_⟩
      have t := (x_limit m 0).div dv one_ne_zero
      rw [div_one] at t
      apply t.congr'
      filter_upwards [self_mem_nhdsWithin] with a ha
      change 0 < (a:ℝ) at ha
      have e := Kone ha.le m 0
      simp [scaled]
      simp at e
      exact (div_eq_iff (by positivity : 1+a ≠ 0)).mpr (e.symm.trans (mul_comm _ _))
    | succ d ih =>
      obtain ⟨c,hc,h⟩ := ih (by omega)
      have t := (h.add (correction_limit (show d+3 ≤ m by omega))).div dv one_ne_zero
      rw [add_zero,div_one] at t
      refine ⟨c,hc,t.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact (scaled_start ha (by omega)).symm
  | succ i ih =>
    induction d with
    | zero =>
      obtain ⟨c,hc,h⟩ := ih 1 (by omega)
      have t := h.div dv one_ne_zero
      rw [div_one] at t
      refine ⟨c,hc,t.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with a ha
      change 0 < (a:ℝ) at ha
      have e := Kone ha.le m (i+1)
      simp at e
      simp only [Pi.div_apply,scaled,Nat.add_zero]
      rw [div_eq_iff (by positivity : 1+a ≠ 0),div_mul_eq_mul_div,e.symm.trans (mul_comm _ _)
        |>.symm]
    | succ d ih' =>
      obtain ⟨c,hc,h⟩ := ih (d+2) (by omega)
      obtain ⟨b,hb,g⟩ := ih' (by omega)
      have t := (h.add g).div dv one_ne_zero
      rw [div_one] at t
      refine ⟨c+b,add_pos hc hb,t.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with a ha
      change 0 < (a:ℝ) at ha
      have e := Kmore ha.le m (i+1) d (by omega)
      simp at e
      simp only [Pi.div_apply,scaled]
      let n := i+1+d
      rw [show i+(d+2) = n+1 by omega, show i+1+(d+1) = n+1 by omega,
        show i+1+d = n by rfl, pow_succ,div_eq_iff (by positivity : 1+a ≠ 0),
        div_mul_eq_mul_div, ← mul_div_mul_right _ (a^n) ha.ne', ← add_div]
      apply congrArg (fun t => t / (a^n * a))
      linarith

theorem positive_coefficient (n : ℕ) : ∀ᶠ a in Z, 0 < Q (n+3) a (n+3) 0 := by
  obtain ⟨c,hc,h⟩ := scaled_limit (n+3) (n+1) 0 (by omega)
  filter_upwards [self_mem_nhdsWithin,h.eventually (lt_mem_nhds hc)] with a ha hs
  change 0 < (a:ℝ) at ha
  rw [Qedge ha.le n]
  have hh := (lt_div_iff₀ (pow_pos ha (n+1+0))).mp hs
  simpa using hh

#print axioms positive_coefficient
end Feedback.General
end

noncomputable section
open Set Filter Topology
namespace Feedback.General

local notation "Z" => 𝓝[>] (0:ℝ)

variable {m i d n : ℕ} {a r k : ℝ} {U V : ℝ → Table} {A : Table}

def Lim (m : ℕ) (U : ℝ → Table) (A : Table) : Prop :=
  ∀ i d, i+d ≤ m → Tendsto (fun r => U r i d) Z (𝓝 (A i d))

lemma to_zero : Tendsto (fun r : ℝ => r) Z (𝓝 0) := nhdsWithin_le_nhds

lemma recover (ha : 0 < a)
    (hb : ∀ d, d ≤ m → Tendsto (fun r => U r 0 d) Z (𝓝 (A 0 d)))
    (hl : ∀ i d, i+d+1 ≤ m → Tendsto (fun r => L a (U r) i d) Z (𝓝 (L a A i d))) :
    Lim m U A := by
  intro i d hd
  induction i generalizing d with
  | zero => exact hb d (by omega)
  | succ i ih =>
    induction d using Nat.strong_induction_on with
    | h d prev =>
      have hp : Tendsto (fun r => if 2 ≤ d then a * U r (i+1) (d-1) else 0) Z
          (𝓝 (if 2 ≤ d then a * A (i+1) (d-1) else 0)) := by
        by_cases h : 2 ≤ d
        · simp only [if_pos h]
          exact (prev (d-1) (by omega) (by omega)).const_mul a
        · simp only [if_neg h]; exact tendsto_const_nhds
      have he : (if d = 0 then (1:ℝ) else 1+a) ≠ 0 := by split <;> positivity
      have eq (w : Table) : (L a w i d + w i (d+1) +
          (if 2 ≤ d then a * w (i+1) (d-1) else 0)) / (if d = 0 then 1 else 1+a)
          = w (i+1) d := by
        unfold L
        apply (div_eq_iff he).2
        ring
      have t := (((hl i d (by omega)).add (ih (d+1) (by omega))).add hp).div_const
        (if d = 0 then 1 else 1+a)
      rw [eq A] at t
      exact t.congr' (Eventually.of_forall (fun r => eq (U r)))

lemma Lim.Mlim (h : Lim m U A) (hd : i+d+1 ≤ m) :
    Tendsto (fun r => M (U r) i d) Z (𝓝 (M A i d)) := by
  have t := h (i+1) 0 (by omega)
  unfold M
  by_cases h0 : d = 0
  · simp only [if_pos h0]; exact t.neg
  by_cases h1 : d = 1
  · simp only [if_neg h0, if_pos h1]; exact t
  simp only [if_neg h0,if_neg h1]; exact tendsto_const_nhds

lemma Lim.Jlim (h : Lim m U A) (i d : ℕ) :
    Tendsto (fun r => J m (U r) i d) Z (𝓝 (J m A i d)) := by
  unfold J
  by_cases e : i = 0 ∧ d = 1
  · simp only [if_pos e]; exact h m 0 (by omega)
  simp only [if_neg e]; exact tendsto_const_nhds

lemma Lim.Slim (h : Lim m U A) (a : ℝ) (hd : i+d+1 ≤ m) :
    Tendsto (fun r => S m a (U r) i d) Z (𝓝 (S m a A i d)) := by
  have t := (h i d (by omega)).sub (h i (d+1) (by omega))
  unfold S
  by_cases e : i = 0 ∧ 2 ≤ d
  · simp only [if_pos e]
    exact t.add ((h (m-d+1) (d-1) (by omega)).const_mul _)
  simp only [if_neg e,add_zero]
  exact t

lemma Lim.Blim (h : Lim m U A) (hd : i+d+1 ≤ m) :
    Tendsto (fun r => B m r (U r) i d) Z (𝓝 (M A i d)) := by
  simpa only [B,zero_mul,add_zero] using (h.Mlim hd).add (to_zero.mul (h.Jlim i d))

lemma Lim.Tlim (h : Lim m U A) (a k : ℝ) (hd : i+d+1 ≤ m) :
    Tendsto (fun r => T m a k r (U r) i d) Z (𝓝 (S m a A i d)) := by
  have u : Tendsto (fun r => if i = 0 then U r (m-d) d else 0) Z
      (𝓝 (if i = 0 then A (m-d) d else 0)) := by
    by_cases e : i = 0
    · simp only [if_pos e]; exact h (m-d) d (by omega)
    simp only [if_neg e]; exact tendsto_const_nhds
  simpa only [T,B,zero_mul,add_zero] using (h.Slim a hd).add
    (to_zero.mul (u.add ((h.Blim hd).const_mul k)))

def times (n : ℕ) (U : ℝ → Table) (r : ℝ) (i d : ℕ) := r^n * U r i d

lemma L_times (a r : ℝ) (n i d : ℕ) (U : ℝ → Table) :
    L a (times n U r) i d = r^n * L a (U r) i d := by
  unfold L times
  split_ifs <;> ring

lemma T_times (m : ℕ) (a k r : ℝ) (n i d : ℕ) (U : ℝ → Table) :
    T m a k r (times n U r) i d = r^n * T m a k r (U r) i d := by
  unfold T S J M times
  split_ifs <;> ring

def Perturb (m : ℕ) (a k : ℝ) (U V : ℝ → Table) : Prop :=
  ∀ i d, i+d+1 ≤ m → ∀ᶠ r in Z,
    L a (U r) i d = r * T m a k r (U r) i d + V r i d

/-- A polynomial bound suffices. Remove one power of r at a time by
forward substitution at r=0. -/
lemma stable (ha : 0 < a) (h : Perturb m a k U V)
    (hb : ∀ d, d ≤ m → Tendsto (fun r => U r 0 d) Z (𝓝 (A 0 d)))
    (hv : ∀ i d, i+d+1 ≤ m → Tendsto (fun r => V r i d) Z (𝓝 (L a A i d)))
    (hn : Lim m (times (n+1) U) 0) : Lim m U A := by
  have small : Lim m (times 1 U) 0 := by
    induction n with
    | zero => exact hn
    | succ n ih =>
      apply ih
      apply recover ha
      · intro d hd
        have t := (to_zero.pow (n+1)).mul (hb d hd)
        simpa only [times,zero_pow (Nat.succ_ne_zero _),zero_mul,Pi.zero_apply] using t
      · intro i d hd
        have he := (hn.Tlim a k hd).add ((to_zero.pow (n+1)).mul (hv i d hd))
        have hz : S m a 0 i d + (0:ℝ)^(n+1)*L a A i d = L a 0 i d := by
          simp [L,S]
        rw [hz] at he
        apply he.congr'
        filter_upwards [h i d hd] with r er
        rw [L_times,T_times,er,pow_succ r (n+1)]
        ring
  apply recover ha hb
  intro i d hd
  have t := (small.Tlim a k hd).add (hv i d hd)
  rw [show S m a 0 i d = 0 by simp [S], zero_add] at t
  apply t.congr'
  filter_upwards [h i d hd] with r er
  rw [T_times, pow_one, er]

def quot (U : ℝ → Table) (A : Table) (r : ℝ) (i d : ℕ) := (U r i d - A i d)/r

lemma L_quot (a r : ℝ) (i d : ℕ) (U : ℝ → Table) (A : Table) :
    L a (quot U A r) i d = (L a (U r) i d - L a A i d) / r := by
  unfold L quot
  split_ifs <;> ring

end Feedback.General
end

noncomputable section
open Set Filter Topology
namespace Feedback.General

local notation "Z" => 𝓝[>] (0:ℝ)
variable {m i j d : ℕ} {a p r k : ℝ}

def raw (w : Table) (r : ℝ) (i j : ℕ) :=
  if i = 0 then r else w i (j+1) - w i j

lemma vertical (h : Rates a (1-r) p) (hi : i+1 ≤ j) (hj : j ≤ m) :
    let w := W m a (1-r) p
    (1+rate m a p j)*raw w r (i+1) j =
      rate m a p (j+1)*raw w r (i+1) (j+1) + (1-r)*raw w r i (j-1) +
      r*raw w r i j + if i = 0 then r*(r*raw w r j j +
        rate m a p (j+1)*raw w r (j+1) (j+1)) else 0 := by
  have h₁ := W_rows h m (i+1) j (by omega) hi (by omega)
  have h₂ := W_rows h m (i+1) (j+1) (by omega) (by omega) (by omega)
  dsimp only
  cases i with
  | zero =>
    have hg := diagonal_step h (show 1 ≤ j by omega) le_rfl (show j ≤ m+1 by omega)
    simp [raw,service,show j ≠ 0 by omega] at h₁ h₂ ⊢
    linear_combination h₂ - h₁ + r*hg
  | succ i =>
    simp [raw,service] at h₁ h₂ ⊢
    rw [Nat.sub_add_cancel (show 1 ≤ j by omega)]
    linear_combination h₂ - h₁

def mix (a k r : ℝ) := k*r^2/a

def rawD (m : ℕ) (a k r : ℝ) (i d : ℕ) :=
  raw (W m a (1-r) (mix a k r)) r i (m-d)

def V (m : ℕ) (a k r : ℝ) (i d : ℕ) := rawD m a k r i d / r
def change (m : ℕ) (a r : ℝ) (i d : ℕ) := (V m a 2 r i d - V m a 1 r i d)/r^2

lemma mix_valid (ha : 0 < a) (hk : 0 < k) :
    ∀ᶠ r in Z, 0 < r ∧ r < 1/2 ∧ mix a k r ∈ Ioo (0:ℝ) 1 := by
  have h : Tendsto (mix a k) Z (𝓝 0) := by
    unfold mix
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div]
      using ((to_zero.pow 2).const_mul k).div_const a
  filter_upwards [self_mem_nhdsWithin,to_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    h.eventually (gt_mem_nhds zero_lt_one)] with r hr hr' hm
  change 0 < (r:ℝ) at hr
  exact ⟨hr,hr',by unfold mix; positivity,hm⟩

lemma rates_mix (ha : 0 < a) (hk : 0 < k) :
    ∀ᶠ r in Z, Rates a (1-r) (mix a k r) := by
  filter_upwards [mix_valid ha hk] with r hr
  exact ⟨ha.le,by linarith [hr.2.1],by linarith [hr.1],Ioo_subset_Icc_self hr.2.2⟩

lemma raw_equation (ha : 0 < a) (h : Rates a (1-r) (mix a k r)) (hd : i+d+1 ≤ m) :
    L a (rawD m a k r) i d = r * T m a k r (rawD m a k r) i d := by
  have e := vertical h (show i+1 ≤ m-d by omega) (show m-d ≤ m by omega)
  let w := W m a (1-r) (mix a k r)
  change (1+rate m a (mix a k r) (m-d))*raw w r (i+1) (m-d) = _ at e
  have hh : a * mix a k r = k*r^2 := by unfold mix; field_simp
  unfold L T S J M rawD
  dsimp only [w] at e
  by_cases hd0 : d = 0
  · subst d
    have h₀ : rate m a (mix a k r) m = k*r^2 := by simp [rate,hh]
    have h₁ := rate_zero a (mix a k r) (show m < m+1 by omega)
    by_cases hi : i = 0 <;> simp [hi,h₀,h₁] at e ⊢ <;> linear_combination e
  by_cases hd1 : d = 1
  · subst d
    have h₀ : rate m a (mix a k r) (m-1) = a := if_pos (by omega)
    have h₁ : rate m a (mix a k r) m = k*r^2 := by simp [rate,hh]
    by_cases hi : i = 0 <;>
      simp [hi,h₀,h₁, show m-1+1=m by omega, show m-1-1=m-2 by omega] at e ⊢ <;>
      linear_combination e
  have h₀ : rate m a (mix a k r) (m-d) = a := if_pos (by omega)
  have h₁ : rate m a (mix a k r) (m-d+1) = a := if_pos (by omega)
  by_cases hi : i = 0 <;>
    simp only [hi,h₀,h₁, hd0,hd1, show 2 ≤ d by omega, show m-d-1=m-(d+1) by omega,
      show m-(d-1)=m-d+1 by omega, and_false, and_true, if_false,if_true,eq_self] at e ⊢ <;>
    linear_combination e

lemma V_eq (ha : 0 < a) (hk : 0 < k) (m : ℕ) :
    Perturb m a k (V m a k) 0 := by
  intro i d hd
  filter_upwards [rates_mix ha hk] with r h
  have e := raw_equation ha h hd
  have eq : L a (V m a k r) i d = L a (rawD m a k r) i d / r := by
    unfold V L
    split_ifs <;> ring
  have et : T m a k r (V m a k r) i d = T m a k r (rawD m a k r) i d / r := by
    unfold V T S J M
    split_ifs <;> ring
  rw [eq,et,e]
  simp only [Pi.zero_apply]
  ring

lemma change_eq (ha : 0 < a) (m : ℕ) :
    Perturb m a 2 (change m a) (fun r => B m r (V m a 1 r)) := by
  intro i d hd
  filter_upwards [V_eq ha (by norm_num : (0:ℝ)<2) m i d hd, V_eq ha zero_lt_one m i d hd,
    self_mem_nhdsWithin] with r h₂ h₁ hr
  change 0 < (r:ℝ) at hr
  have el : L a (change m a r) i d =
      (L a (V m a 2 r) i d - L a (V m a 1 r) i d) / r^2 := by
    unfold change L
    split_ifs <;> ring
  have et : T m a 2 r (change m a r) i d =
      (T m a 2 r (V m a 2 r) i d - T m a 2 r (V m a 1 r) i d) / r^2 := by
    unfold change T S J M
    split_ifs <;> ring
  have ek : T m a 2 r (V m a 1 r) i d =
      T m a 1 r (V m a 1 r) i d + r * B m r (V m a 1 r) i d := by
    unfold T B
    ring
  rw [el, h₂, h₁, et, ek]
  simp only [Pi.zero_apply]
  field_simp
  ring

lemma Vbase (m : ℕ) (a k : ℝ) (hr : 0 < r) (d : ℕ) : V m a k r 0 d = 1 := by
  simp [V,rawD,raw,hr.ne']

lemma chbase (m : ℕ) (a : ℝ) (hr : 0 < r) (d : ℕ) : change m a r 0 d = 0 := by
  simp [change,Vbase m a _ hr]

lemma rW (ha : 0 < a) (hk : 0 < k) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m+2) :
    Tendsto (fun r => r * W m a (1-r) (mix a k r) i j) Z (𝓝 0) := by
  have t := to_zero.mul_const (3*((m:ℝ)+2))
  rw [zero_mul] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
  · filter_upwards [rates_mix ha hk,self_mem_nhdsWithin] with r h hr
    exact mul_nonneg (le_of_lt hr) (W_bounds h hi hij hj).1
  · filter_upwards [rates_mix ha hk,mix_valid ha hk] with r h hr
    apply mul_le_mul_of_nonneg_left _ hr.1.le
    apply (W_bounds h hi hij hj).2.trans
    unfold barrier
    push_cast
    have h' := div_le_div_of_nonneg_left (by positivity : 0 ≤ (m:ℝ)+2)
      (by norm_num : (0:ℝ) < 1/2) (by linarith [hr.2.1] : (1:ℝ)/2 ≤ 1-r)
    linarith

lemma lim_V (ha : 0 < a) (hk : 0 < k) (m : ℕ) : Lim m (V m a k) (X a) := by
  apply stable (n := 1) ha (V_eq ha hk m)
  · intro d _
    rw [X0]
    exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
      fun r hr => (Vbase m a k hr d).symm)
  · intro i d _
    rw [LX ha.le]
    exact tendsto_const_nhds
  · intro i d hd
    simp only [Pi.zero_apply]
    by_cases e : i = 0
    · subst i
      have t := to_zero.pow 2
      rw [zero_pow (by decide : 2 ≠ 0)] at t
      apply t.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [times,Vbase m a k hr,mul_one]
    have h₀ := rW ha hk (show 1 ≤ i by omega) (show i ≤ m-d by omega) (show m-d ≤ m+2 by omega)
    have h₁ := rW ha hk (show 1 ≤ i by omega) (show i ≤ m-d+1 by omega)
      (show m-d+1 ≤ m+2 by omega)
    have t := h₁.sub h₀
    rw [sub_zero] at t
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < (r:ℝ) at hr
    simp only [times,V,rawD,raw,if_neg e]
    field_simp
    ring

lemma lim_change (ha : 0 < a) (m : ℕ) : Lim m (change m a) (Y a) := by
  apply stable (n := 1) ha (change_eq ha m)
  · intro d _
    rw [Y0]
    exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
      fun r hr => (chbase m a hr d).symm)
  · intro i d hd
    rw [LY ha.le]
    exact (lim_V ha zero_lt_one m).Blim hd
  · intro i d hd
    have t := (lim_V ha (by norm_num : (0:ℝ)<2) m i d hd).sub (lim_V ha zero_lt_one m i d hd)
    rw [sub_self] at t
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < (r:ℝ) at hr
    simp only [times,change]
    field_simp

lemma lim_P (ha : 0 < a) (m : ℕ) :
    Lim m (quot (V m a 1) (X a)) (P m a) := by
  apply recover ha
  · intro d _
    rw [P0]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp [quot,Vbase m a 1 hr]
  · intro i d hd
    rw [LP ha.le]
    apply ((lim_V ha zero_lt_one m).Tlim a 1 hd).congr'
    filter_upwards [V_eq ha zero_lt_one m i d hd,self_mem_nhdsWithin] with r h hr
    change 0 < (r:ℝ) at hr
    rw [L_quot,h,LX ha.le]
    simp [hr.ne']

theorem lim_Q (ha : 0 < a) (m : ℕ) :
    Lim m (quot (change m a) (Y a)) (Q m a) := by
  apply recover ha
  · intro d _
    rw [Q0]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp [quot,chbase m a hr]
  · intro i d hd
    rw [LQ ha.le]
    have t := (((lim_change ha m).Tlim a 2 hd).add ((lim_P ha m).Mlim hd)).add
      ((lim_V ha zero_lt_one m).Jlim i d)
    apply t.congr'
    filter_upwards [change_eq ha m i d hd,self_mem_nhdsWithin] with r h hr
    change 0 < (r:ℝ) at hr
    rw [L_quot,h,LY ha.le]
    unfold B M quot
    split_ifs <;> field_simp <;> ring

#print axioms lim_Q

lemma gap_V (ha : 0 < a) (hk : 0 < k) (hm : 1 ≤ m) :
    ∀ᶠ r in Z, gap m a (1-r) (mix a k r) = 1 + r^2 * V m a k r m 0 := by
  filter_upwards [rates_mix ha hk,self_mem_nhdsWithin] with r h hr
  change 0 < (r:ℝ) at hr
  have e := diagonal_step h hm le_rfl (show m ≤ m+1 by omega)
  rw [rate_zero a _ (show m < m+1 by omega)] at e
  simp only [zero_mul,add_zero] at e
  unfold gap
  rw [e]
  simp only [V,rawD,raw,if_neg (show m ≠ 0 by omega),Nat.sub_zero]
  field_simp
  ring

theorem asymptotic_gain (ha : 0 < a) (hm : 3 ≤ m) :
    Tendsto (fun r => (gap m a (1-r) (mix a 2 r) - gap m a (1-r) (mix a 1 r))/r^5)
      Z (𝓝 (Q m a m 0)) := by
  apply (lim_Q ha m m 0 le_rfl).congr'
  filter_upwards [gap_V ha zero_lt_one (show 1 ≤ m by omega),
    gap_V ha (by norm_num : (0:ℝ)<2) (show 1 ≤ m by omega),self_mem_nhdsWithin] with r e₁ e₂ hr
  change 0 < (r:ℝ) at hr
  have hy : Y a m 0 = 0 := by
    simpa only [Nat.sub_add_cancel (show 2 ≤ m by omega)] using Yedge ha.le (m-2)
  rw [e₁,e₂,quot,hy,change]
  field_simp
  ring

/-- Two actual mixed equilibria with increasing reward and increasing
position-m payoff. a=λ/μ, r=1-q, and p,t are admission probabilities. -/
def Reversal (m : ℕ) (a r μ : ℝ) :=
  let p := mix a 1 r
  let t := mix a 2 r
  let R := reward m a (1-r) μ p
  let S' := reward m a (1-r) μ t
  R ∈ interval m a (1-r) μ ∧ S' ∈ interval m a (1-r) μ ∧ R < S' ∧
    Mixed m a (1-r) μ R p ∧ Mixed m a (1-r) μ S' t ∧
    payoff a (1-r) μ p R m < payoff a (1-r) μ t S' m

/-- For every m ≥ 3, take a sufficiently small positive a, then take
a sufficiently small positive failure probability. The choices b=r²
and 2r² reverse the proposed comparison for every time scale. -/
theorem all_reversals (hm : 3 ≤ m) :
    ∀ᶠ a in Z, 0 < a ∧ ∀ᶠ r in Z, (1-r) ∈ Ioo (0:ℝ) 1 ∧
      ∀ μ : ℝ, 0 < μ → Reversal m a r μ := by
  have hQ : ∀ᶠ a in Z, 0 < Q m a m 0 := by
    simpa only [Nat.sub_add_cancel hm] using positive_coefficient (m-3)
  filter_upwards [self_mem_nhdsWithin,hQ] with a ha hs
  change 0 < (a:ℝ) at ha
  refine ⟨ha,?_⟩
  filter_upwards [mix_valid ha zero_lt_one,mix_valid ha (by norm_num : (0:ℝ)<2),
    (asymptotic_gain ha hm).eventually (lt_mem_nhds hs)] with r hp ht hg
  have hr := hp.1
  have hq : 1-r ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hp.2.1], by linarith⟩
  refine ⟨hq,?_⟩
  intro μ hμ
  have hm' : 1 ≤ m := by omega
  obtain ⟨h₁,h₂⟩ := mixed_of_p hm' ha hq hμ hp.2.2
  obtain ⟨h₃,h₄⟩ := mixed_of_p hm' ha hq hμ ht.2.2
  have hlt : mix a 1 r < mix a 2 r :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by norm_num) (pow_pos hr 2)) ha
  have he := reward_strict hm' ha hq hμ (Ioo_subset_Icc_self hp.2.2)
    (Ioo_subset_Icc_self ht.2.2) hlt
  refine ⟨h₁,h₃,he,h₂,h₄,?_⟩
  rw [h₂.eq_gap,h₄.eq_gap]
  have hh := (lt_div_iff₀ (pow_pos hr 5)).mp hg
  rw [zero_mul] at hh
  exact div_lt_div_of_pos_right (sub_pos.mp hh) hμ

theorem exactly_one_two (hm : 1 ≤ m) :
    (∀ a q μ : ℝ, 0 < a → q ∈ Ioo (0:ℝ) 1 → 0 < μ → Paradox m a q μ) ↔
    m = 1 ∨ m = 2 := by
  constructor
  · intro h
    by_contra hbad
    obtain ⟨a,ha,hs⟩ := (all_reversals (show 3 ≤ m by omega)).exists
    obtain ⟨r,hq,he⟩ := hs.exists
    obtain ⟨h₁,h₂,hrs,hp,ht,hz⟩ := he 1 zero_lt_one
    exact hz.asymm (h a (1-r) 1 ha hq zero_lt_one _ _ _ _ h₁ h₂ hrs hp ht)
  · rintro (rfl|rfl) a q μ ha hq hμ
    · exact (paradox_one_two ha hq hμ).1
    · exact (paradox_one_two ha hq hμ).2

#print axioms asymptotic_gain
#print axioms all_reversals
#print axioms exactly_one_two
end Feedback.General
end
