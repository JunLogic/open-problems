import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! P27. Every coupling on the three-point support is represented by its
    27 atom masses. No independence or exchangeability assumption is made
    on the competing couplings. -/
namespace JointMix

open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
abbrev Triple := Fin 3 × Fin 3 × Fin 3
abbrev Law := Triple → ℝ

def E (q : Law) (f : Triple → ℝ) : ℝ := ∑ x, q x * f x
def val (i : Fin 3) : ℝ := if i = 0 then 0 else if i = 1 then 1 else 3
def cost (a b : Fin 3) : ℝ := max (val a + val b - 2) 0
def count (v : Fin 3) (x : Triple) : ℝ :=
  (if x.1 = v then 1 else 0) +
  (if x.2.1 = v then 1 else 0) +
  (if x.2.2 = v then 1 else 0)
def pairAverage (x : Triple) : ℝ :=
  (cost x.1 x.2.1 + cost x.1 x.2.2 + cost x.2.1 x.2.2) / 3
def average (q : Law) : ℝ := E q pairAverage
def worst (q : Law) : ℝ :=
  max (E q fun x => cost x.1 x.2.1)
    (max (E q fun x => cost x.1 x.2.2) (E q fun x => cost x.2.1 x.2.2))

def UniformMarginals (q : Law) : Prop :=
  (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1) ∧
  ∀ v : Fin 3,
    E q (fun x => if x.1 = v then 1 else 0) = 1/3 ∧
    E q (fun x => if x.2.1 = v then 1 else 0) = 1/3 ∧
    E q (fun x => if x.2.2 = v then 1 else 0) = 1/3

def ConstantSum (q : Law) : Prop :=
  ∀ x, q x ≠ 0 → val x.1 + val x.2.1 + val x.2.2 = 4

def witness (x : Triple) : ℝ :=
  if count 1 x = 3 then 1/3
  else if count 1 x = 0 ∧ (count 2 x = 1 ∨ count 2 x = 2) then 1/9
  else 0

def jointWitness (x : Triple) : ℝ :=
  if x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2 then 1/6 else 0

theorem atomCertificate (x : Triple) :
    (-2 * count 0 x + 10 * count 2 x) / 9 ≤ pairAverage x := by
  rcases x with ⟨a,b,c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [Fin.ext_iff, count, pairAverage, cost, val, max_def]

theorem expectation_count {q : Law} (hq : UniformMarginals q) (v : Fin 3) :
    E q (count v) = 1 := by
  have ⟨ha,hb,hc⟩ := hq.2.2 v
  unfold E at *
  unfold count
  simp only [mul_add, Finset.sum_add_distrib]
  rw [ha,hb,hc]
  norm_num

theorem average_le_worst (q : Law) : average q ≤ worst q := by
  have h : average q =
      (E q (fun x => cost x.1 x.2.1) + E q (fun x => cost x.1 x.2.2) +
        E q (fun x => cost x.2.1 x.2.2)) / 3 := by
    unfold average E pairAverage
    calc
      _ = ∑ x : Triple, (q x * cost x.1 x.2.1 + q x * cost x.1 x.2.2 +
          q x * cost x.2.1 x.2.2) * (3:ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by
        simp only [← Finset.sum_mul, Finset.sum_add_distrib, div_eq_mul_inv]
  rw [h]
  unfold worst
  linarith [le_max_left (E q fun x => cost x.1 x.2.1)
      (max (E q fun x => cost x.1 x.2.2) (E q fun x => cost x.2.1 x.2.2)),
    (le_max_left (E q fun x => cost x.1 x.2.2)
      (E q fun x => cost x.2.1 x.2.2)).trans
        (le_max_right (E q fun x => cost x.1 x.2.1) _),
    (le_max_right (E q fun x => cost x.1 x.2.2)
      (E q fun x => cost x.2.1 x.2.2)).trans
        (le_max_right (E q fun x => cost x.1 x.2.1) _)]

theorem average_bound {q : Law} (hq : UniformMarginals q) : 8/9 ≤ average q := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (atomCertificate x) (hq.1 x)
  have hc0 := expectation_count hq 0
  have hc2 := expectation_count hq 2
  unfold E at hc0 hc2
  have hleft : (∑ x, q x * ((-2 * count 0 x + 10 * count 2 x) / 9)) = 8/9 := by
    calc
      _ = ∑ x : Triple, (-2 * (q x * count 0 x) + 10 * (q x * count 2 x)) / 9 := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hc0, hc2]
        norm_num
  rw [hleft] at h
  exact h

theorem constant_sum_average {q : Law} (hq : UniformMarginals q)
    (hm : ConstantSum q) : average q = 1 := by
  have point : ∀ x : Triple, val x.1 + val x.2.1 + val x.2.2 = 4 → pairAverage x = 1 := by
    rintro ⟨a,b,c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      norm_num [Fin.ext_iff, val, pairAverage, cost, max_def]
  unfold average E
  rw [← hq.2.1]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : q x = 0
  · simp [hx]
  · rw [point x (hm x hx), mul_one]

theorem witness_marginals : UniformMarginals witness := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a,b,c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [Fin.ext_iff, witness, count]
  · norm_num [Fin.ext_iff, witness, count, Fintype.sum_prod_type, Fin.sum_univ_three]
  · intro v
    fin_cases v
    all_goals
      simp only [E, Fintype.sum_prod_type, Fin.sum_univ_three]
      norm_num [Fin.ext_iff, witness, count]

theorem witness_values : average witness = 8/9 ∧ worst witness = 8/9 := by
  simp only [average, worst, E, Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num [Fin.ext_iff, witness, count, pairAverage, cost, val, max_def]

theorem joint_witness : UniformMarginals jointWitness ∧ ConstantSum jointWitness ∧
    worst jointWitness = 1 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨a,b,c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [Fin.ext_iff, jointWitness]
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num [Fin.ext_iff, jointWitness]
  · intro v
    fin_cases v
    all_goals
      simp only [E, Fintype.sum_prod_type, Fin.sum_univ_three]
      norm_num [Fin.ext_iff, jointWitness]
  · rintro ⟨a,b,c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [Fin.ext_iff, jointWitness, val]
  · simp only [worst, E, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num [Fin.ext_iff, jointWitness, val, cost, max_def]

theorem optimality_and_counterexample :
    (∀ q : Law, UniformMarginals q → 8/9 ≤ average q ∧ 8/9 ≤ worst q) ∧
    (∃ q : Law, UniformMarginals q ∧ average q = 8/9 ∧ worst q = 8/9) ∧
    (∀ q : Law, UniformMarginals q → ConstantSum q → average q = 1 ∧ 1 ≤ worst q) ∧
    (∃ q : Law, UniformMarginals q ∧ ConstantSum q ∧ worst q = 1) := by
  refine ⟨?_, ⟨witness, witness_marginals, witness_values⟩, ?_, ⟨jointWitness, joint_witness⟩⟩
  · intro q hq
    exact ⟨average_bound hq, (average_bound hq).trans (average_le_worst q)⟩
  · intro q hq hm
    have ha := constant_sum_average hq hm
    exact ⟨ha, ha ▸ average_le_worst q⟩

#print axioms optimality_and_counterexample
#print axioms average_bound
#print axioms witness_marginals
#print axioms witness_values
#print axioms joint_witness
#print axioms constant_sum_average
end
end JointMix
