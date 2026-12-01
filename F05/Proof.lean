import Mathlib.Tactic

namespace F05

/-- Largest source price up to and including this row of an exchange chain. -/
def peak (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0
  | n + 1 => max (peak x n) (x (n + 1))

private theorem le_peak (x : ℕ → ℝ) (n : ℕ) : x n ≤ peak x n := by
  cases n with
  | zero => rfl
  | succ n => exact le_max_right _ _

private theorem peak_le_later (x : ℕ → ℝ)
    (ordered : ∀ i j, i + 2 ≤ j → x i ≤ x j) (n j : ℕ) (hj : n + 2 ≤ j) :
    peak x n ≤ x j := by
  induction n with
  | zero => exact ordered 0 j hj
  | succ n ih =>
    exact max_le (ih (by omega)) (ordered _ j hj)

/-- Total signed exchange loss for a bounded, coordinatewise increasing slope.
The sampled prices are ordered; source prices can invert at adjacent rows.
There is no assumption on the sum of losses. Outside the finite chain the
sequences may be extended constantly, with the last source extended by the
maximum source when necessary. -/
theorem ordered_chain_loss (x y : ℕ → ℝ) (H : ℝ → ℝ → ℝ) (lo hi : ℝ)
    (ordered : ∀ i j, i + 2 ≤ j → x i ≤ x j) (hy : Monotone y)
    (hxH : ∀ b, Monotone (fun a => H a b)) (hyH : ∀ a, Monotone (H a))
    (lower : ∀ a b, lo ≤ H a b) (upper : ∀ a b, H a b ≤ hi) (n : ℕ) :
    ∑ i ∈ Finset.range n, (H (x i) (y i) - H (x (i+1)) (y i)) ≤ hi - lo := by
  have step : ∀ k : ℕ, ∑ i ∈ Finset.range (k+1),
      (H (x i) (y i) - H (x (i+1)) (y i)) ≤ H (peak x k) (y k) - lo := by
    intro k
    induction k with
    | zero =>
      simpa [peak] using (sub_le_sub_left (lower (x 1) (y 0)) (H (x 0) (y 0)))
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have donor := hxH (y (k+1)) (le_peak x (k+1))
      have recv : H (peak x k) (y k) ≤ H (x (k+1+1)) (y (k+1)) :=
        (hyH _ (hy (Nat.le_succ k))).trans (hxH _ (peak_le_later x ordered k _ (by omega)))
      linarith
  cases n with
  | zero => simpa using (sub_nonneg.mpr ((lower 0 0).trans (upper 0 0)))
  | succ n => exact (step n).trans (sub_le_sub_right (upper _ _) _)

noncomputable def call (x y z K : ℝ) : ℝ := max ((x+y+z)/3-K) 0

private theorem call_diff (x y a b K : ℝ) (hab : a ≤ b) :
    0 ≤ call x y b K - call x y a K ∧
      call x y b K - call x y a K ≤ (b-a)/3 := by
  simp only [call, max_def]
  constructor <;> split_ifs <;> linarith

/-- Exact finite binary repair. w is row mass, p high-endpoint mass,
and the weighted-mean hypothesis is equality of the two quoted means. -/
theorem binary_repair {ι : Type*} [Fintype ι] (w p x y : ι → ℝ) (a b K : ℝ)
    (hab : a < b) (hw : ∀ i, 0 ≤ w i) (_hp : ∀ i, 0 ≤ p i ∧ p i ≤ w i)
    (hy : ∀ i, a ≤ y i ∧ y i ≤ b)
    (mean : ∑ i, (w i * (a - y i) + (b-a)*p i) = 0) :
    ∃ q : ι → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ w i) ∧ (∑ i, q i) = ∑ i, p i ∧
      (∀ i, w i * (a-y i) + (b-a)*q i = 0) ∧
      (b-a) * (∑ i, |p i - q i|) = ∑ i, |w i * (a-y i) + (b-a)*p i| ∧
      |∑ i, (p i-q i)*(call (x i) (y i) b K-call (x i) (y i) a K)| ≤
        (∑ i, |w i * (a-y i) + (b-a)*p i|)/6 := by
  classical
  let q := fun i => w i * (y i-a)/(b-a)
  have pos : 0 < b-a := sub_pos.mpr hab
  have eqn (i : ι) : (b-a)*q i = w i*(y i-a) := by
    dsimp [q]
    field_simp
  have ed (i : ι) : w i*(a-y i)+(b-a)*p i = (b-a)*(p i-q i) := by
    linear_combination eqn i
  have mass : ∑ i, (p i-q i) = 0 := by
    simp_rw [ed] at mean
    rw [← Finset.mul_sum] at mean
    exact (mul_eq_zero.mp mean).resolve_left pos.ne'
  refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨div_nonneg (mul_nonneg (hw i) (sub_nonneg.mpr (hy i).1)) pos.le,
      (div_le_iff₀ pos).mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right (hy i).2 a) (hw i))⟩
  · rw [Finset.sum_sub_distrib] at mass; linarith
  · intro i; rw [eqn]; ring
  · simp_rw [ed, abs_mul, abs_of_pos pos, Finset.mul_sum]
  · let v := fun i => call (x i) (y i) b K - call (x i) (y i) a K
    have cent : ∑ i, (p i-q i)*v i = ∑ i, (p i-q i)*(v i-(b-a)/6) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mass, zero_mul, sub_zero]
    change |∑ i, (p i-q i)*v i| ≤ _
    rw [cent]
    calc
      _ ≤ ∑ i, |(p i-q i)*(v i-(b-a)/6)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |w i*(a-y i)+(b-a)*p i|/6 := by
        apply Finset.sum_le_sum
        intro i _
        have bounds := call_diff (x i) (y i) a b K hab.le
        have hc : |v i-(b-a)/6| ≤ (b-a)/6 := by
          dsimp [v]; apply abs_le.mpr; constructor <;> linarith [bounds.1, bounds.2]
        rw [ed, abs_mul, abs_mul, abs_of_pos pos]
        calc
          _ ≤ |p i-q i| *((b-a)/6) := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
          _ = _ := by ring
      _ = _ := by rw [Finset.sum_div]

/-- Payoff on (x,x,z,z), strike 1/2. -/
noncomputable def blockCall (x z : ℝ) := max ((x+z)/2-1/2) 0

/-- On the fair two-row first block, exact conditional means force the
two high-endpoint probabilities. The near-endpoint law has defect e. -/
theorem four_date_gap (e u v : ℝ) (he : 0 < e) (hh : e < 1/2)
    (mu : (1-u)*0+u*1=e) (mv : (1-v)*0+v*1=1-e) :
    (blockCall e 0 + blockCall (1-e) 1)/2 -
      ((1-u)*blockCall e 0 + u*blockCall e 1 +
       (1-v)*blockCall (1-e) 0 + v*blockCall (1-e) 1)/2 = e*(1-2*e)/4 ∧
    (|0-e| + |1-(1-e)|)/2 = e := by
  have hu : u = e := by linarith
  have hv : v = 1-e := by linarith
  subst u
  subst v
  constructor
  · simp only [blockCall, max_def]
    split_ifs <;> nlinarith
  · rw [abs_of_nonpos (by linarith : 0-e ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ 1-(1-e))]
    ring

/-- Exchange slopes may differ arbitrarily between rows. Only their increase
within each row is controlled. The ordered samples telescope in price. -/
theorem smooth_chain_loss (H : ℕ → ℝ → ℝ) (u : ℕ → ℝ)
    (lo hi L : ℝ) (hu : Monotone u)
    (bounds : ∀ i z, lo ≤ H i z ∧ H i z ≤ hi)
    (rise : ∀ i a b, a ≤ b → H i b - H i a ≤ L*(b-a)) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), (H i (u i) - H (i+1) (u i)) ≤
      hi-lo + L*(u n-u 0) := by
  have aux : ∀ k : ℕ, ∑ i ∈ Finset.range (k+1), (H i (u i)-H (i+1) (u i)) ≤
      hi-H (k+1) (u k)+L*(u k-u 0) := by
    intro k
    induction k with
    | zero => simp [Finset.sum_range_one, (bounds 0 (u 0)).2]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hr := rise (k+1) (u k) (u (k+1)) (hu (Nat.le_succ k))
      linarith
  linarith [aux n, (bounds (n+1) (u n)).1]

#print axioms smooth_chain_loss
#print axioms four_date_gap
#print axioms ordered_chain_loss
#print axioms binary_repair
end F05
