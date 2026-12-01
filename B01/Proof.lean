import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Arithmetic, probability-aggregation lemmas and event classification for B01.
The paper proof constructs the branching law and proves the hypotheses on its events. -/

namespace B01

/-- The two types at each level and the positive-mean edges of the law. -/
inductive StripType where
  | x (level : ℕ)
  | y (level : ℕ)

def level : StripType → ℕ
  | .x n => n
  | .y n => n

inductive Edge : StripType → StripType → Prop
  | forwardX (n : ℕ) : Edge (.x n) (.x (n + 1))
  | forwardY (n : ℕ) : Edge (.y n) (.y (n + 1))
  | returnX (n : ℕ) : Edge (.x n) (.x 0)
  | returnY (n : ℕ) : Edge (.y n) (.x 0)
  | hubToY : Edge (.x 0) (.y 0)
  | marker (n : ℕ) (even : Even (n + 2)) : Edge (.x (n + 1)) (.y (n + 2))

theorem hessenberg {u v : StripType} (h : Edge u v) : level v ≤ level u + 1 := by
  cases h <;> simp [level]

theorem irreducible (u v : StripType) : Relation.ReflTransGen Edge u v := by
  have toHub : Relation.ReflTransGen Edge u (.x 0) := by
    cases u with
    | x n => exact .single (.returnX n)
    | y n => exact .single (.returnY n)
  have fromX : ∀ n, Relation.ReflTransGen Edge (.x 0) (.x n) := by
    intro n
    induction n with
    | zero => exact .refl
    | succ n ih => exact ih.tail (.forwardX n)
  have fromY : ∀ n, Relation.ReflTransGen Edge (.x 0) (.y n) := by
    intro n
    induction n with
    | zero => exact .single .hubToY
    | succ n ih => exact ih.tail (.forwardY n)
  cases v with
  | x n => exact toHub.trans (fromX n)
  | y n => exact toHub.trans (fromY n)

def K (n : ℕ) : ℕ := 2 ^ (4 * n + 17)

def C : ℕ → ℕ
  | 0 => 1
  | n + 1 => K n * C n

def L (n : ℕ) : ℕ := 2 ^ (2 * n + 16) * C (n + 1)

def D : ℕ → ℕ
  | 0 => 1
  | n + 1 => (K n + L n + 1) * D n

noncomputable def a (n : ℕ) : ℝ := 1 / 2 ^ (3 * n + 8)
noncomputable def b (n : ℕ) : ℝ := (1 / 2 ^ (n + 9)) / C n
noncomputable def r (n : ℕ) : ℝ := (1 / 2 ^ (n + 9)) / D n

theorem C_pos (n : ℕ) : 0 < C n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 0 < K n * C n
    unfold K
    positivity

theorem D_pos (n : ℕ) : 0 < D n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 0 < (K n + L n + 1) * D n
    exact Nat.mul_pos (Nat.succ_pos _) ih

theorem x_trial_mass (n : ℕ) : (K n : ℝ) * a (n + 1) = 2 ^ (n + 6) := by
  unfold K a
  push_cast
  have h : 4 * n + 17 = (n + 6) + (3 * (n + 1) + 8) := by omega
  rw [h, pow_add]
  field_simp

theorem y_trial_mass (n : ℕ) : (L n : ℝ) * b (n + 1) = 2 ^ (n + 6) := by
  unfold L b
  push_cast
  have hC : (C (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (C_pos (n + 1)).ne'
  have h : 2 * n + 16 = (n + 6) + (n + 1 + 9) := by omega
  rw [h, pow_add]
  field_simp
  ring

theorem marker_budget (n : ℕ) : (C n : ℝ) * b n = 1 / 2 ^ (n + 9) := by
  unfold b
  have hC : (C n : ℝ) ≠ 0 := by exact_mod_cast (C_pos n).ne'
  field_simp
  ring

theorem reset_budget (n : ℕ) : (D n : ℝ) * r n = 1 / 2 ^ (n + 9) := by
  unfold r
  have hD : (D n : ℝ) ≠ 0 := by exact_mod_cast (D_pos n).ne'
  field_simp
  ring

theorem ordinary_budget (n : ℕ) : (2 : ℝ) ^ n * a n ≤ 1 / 2 ^ (n + 8) := by
  unfold a
  have h : 3 * n + 8 = (n + (n + 8)) + n := by omega
  rw [h, pow_add, pow_add]
  have hn : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    _ = (2 : ℝ) ^ n * 2 ^ (n + 8) * 1 := by ring
    _ ≤ (2 : ℝ) ^ n * 2 ^ (n + 8) * 2 ^ n := by
      exact mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

theorem no_success_bound (p : ℝ) (hp : 0 ≤ p) (hle : p ≤ 1) (m : ℕ) :
    (1 - p) ^ m ≤ 1 / (1 + m * p) := by
  have h₁ : 0 ≤ (1 - p) ^ m := pow_nonneg (sub_nonneg.mpr hle) _
  have h₂ : 1 + (m : ℝ) * p ≤ (1 + p) ^ m :=
    one_add_mul_le_pow (by linarith) m
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ ≤ (1 - p) ^ m * (1 + p) ^ m := mul_le_mul_of_nonneg_left h₂ h₁
    _ = ((1 - p) * (1 + p)) ^ m := (mul_pow _ _ _).symm
    _ ≤ 1 ^ m := by gcongr <;> nlinarith [sq_nonneg p]
    _ = 1 := one_pow _

theorem shifted_geometric_budget (k : ℕ) :
    HasSum (fun n : ℕ => 1 / (2 : ℝ) ^ (n + k)) (2 / 2 ^ k) := by
  have h := hasSum_geometric_two.div_const ((2 : ℝ) ^ k)
  convert h using 1
  ext n
  rw [pow_add, div_pow, one_pow, div_div]

theorem eventually_constant_of_no_drop (P : ℕ → Prop) (N : ℕ)
    (step : ∀ n ≥ N, P n → P (n + 1)) :
    (∀ n ≥ N, ¬ P n) ∨ (∃ m ≥ N, ∀ n ≥ m, P n) := by
  by_cases h : ∃ m ≥ N, P m
  · obtain ⟨m, hm, hmP⟩ := h
    refine Or.inr ⟨m, hm, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact hmP
    | succ n hn ih => exact step n (hm.trans hn) ih
  · left
    intro n hn hP
    exact h ⟨n, hn, hP⟩

open MeasureTheory Set
open scoped ENNReal

/-- Summable adjacent drop probabilities force a bounded-or-cofinite
set of burst levels almost surely. No independence between levels is assumed. -/
theorem ae_burst_level_dichotomy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : ℕ → Set Ω)
    (hfin : (∑' n, μ (F n \ F (n + 1))) ≠ ∞) :
    ∀ᵐ w ∂μ, (∃ N, ∀ n ≥ N, w ∉ F n) ∨ (∃ N, ∀ n ≥ N, w ∈ F n) := by
  filter_upwards [ae_finite_setOf_mem (μ := μ) hfin] with w hw
  obtain ⟨N, hN⟩ := hw.bddAbove
  have hstep : ∀ n ≥ N + 1, w ∈ F n → w ∈ F (n + 1) := by
    intro n hn hmem
    by_contra hmiss
    have hn' : n ≤ N := hN ⟨hmem, hmiss⟩
    omega
  rcases eventually_constant_of_no_drop (fun n => w ∈ F n) (N + 1) hstep with
    habs | ⟨m, _, hpres⟩
  · exact Or.inl ⟨N + 1, habs⟩
  · exact Or.inr ⟨m, hpres⟩

/-- A strict countable-union budget leaves a positive-measure good event. -/
theorem positive_after_excluding_failures {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (G : Set Ω) (F : ℕ → Set Ω)
    (hbudget : (∑' n, μ (F n)) < μ G) :
    0 < μ (G \ ⋃ n, F n) := by
  by_contra! h
  have hc : μ (G \ ⋃ n, F n) = 0 := le_antisymm h bot_le
  have hs : G ⊆ (G \ ⋃ n, F n) ∪ ⋃ n, F n := by
    intro w hw
    by_cases hmem : w ∈ ⋃ n, F n
    · exact Or.inr hmem
    · exact Or.inl ⟨hw, hmem⟩
  have hb : μ G ≤ μ (G \ ⋃ n, F n) + μ (⋃ n, F n) :=
    (measure_mono hs).trans (measure_union_le _ _)
  rw [hc, zero_add] at hb
  exact (not_le_of_gt hbudget) (hb.trans (measure_iUnion_le _))

/-- The five possible survival events of a nonempty set, when its three level
flags are recorded. A phase-X burst implies unbounded visits to phase X. -/
theorem five_survival_forms {Ω : Type*} (H X A B : Ω → Prop)
    (hAX : ∀ w, A w → X w) (x e o : Bool) :
    let event := fun w => H w ∨ (x = true ∧ X w) ∨
      (e = true ∧ (A w ∨ B w)) ∨ (o = true ∧ B w)
    (event = H) ∨
    (event = fun w => H w ∨ X w) ∨
    (event = fun w => H w ∨ B w) ∨
    (event = fun w => H w ∨ A w ∨ B w) ∨
    (event = fun w => H w ∨ X w ∨ B w) := by
  cases x <;> cases e <;> cases o <;>
    simp (config := { decide := true }) [funext_iff, or_assoc] <;>
  all_goals
    right; right; right; right
    intro w
    specialize hAX w
    tauto

/-- Observations at the slow-X, fast-X, pure-Y and hub witnesses, respectively.
The columns are global, X phase, odd Y, Y phase, hub and empty-set survival. -/
def signature (i : Fin 6) (w : Fin 4) : Bool :=
  (![![true, true, true, true], ![true, true, false, true],
    ![false, false, true, true], ![false, true, true, true],
    ![false, false, false, true], ![false, false, false, false]] :
    Fin 6 → Fin 4 → Bool) i w

theorem six_signatures_distinct : ∀ i j : Fin 6, i ≠ j →
    ∃ w : Fin 4, signature i w ≠ signature j w := by decide

#print axioms hessenberg
#print axioms irreducible
#print axioms x_trial_mass
#print axioms y_trial_mass
#print axioms marker_budget
#print axioms reset_budget
#print axioms ordinary_budget
#print axioms no_success_bound
#print axioms shifted_geometric_budget
#print axioms eventually_constant_of_no_drop
#print axioms ae_burst_level_dichotomy
#print axioms positive_after_excluding_failures
#print axioms five_survival_forms
#print axioms six_signatures_distinct

end B01
