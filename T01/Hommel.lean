import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! T01. Exact finite comparison of the two fixed-level rejection
    regions and the arbitrary-dependence validity argument. -/
namespace Hommel

abbrev Score := Nat × Nat

-- All scores are in units of 1/180 or 1/1260. In each pair the first
-- number is the original score and the second is the modified score.
def regular5 : List Score :=
  [(180,180),(90,90),(60,60),(45,45),(36,35),(0,0)]
def special5 : List Score :=
  [(180,180),(90,90),(60,60),(45,45),(36,40),(0,0)]
def regular7 : List Score :=
  [(1260,1260),(630,630),(420,420),(315,315),(252,252),(210,210),(180,175),(0,0)]
def special7 : List Score :=
  [(1260,1260),(630,630),(420,420),(315,315),(252,252),(210,210),(180,210),(0,0)]

def add (a b : Score) : Score := (a.1+b.1, a.2+b.2)
def total : List Score → Score
  | [] => (0,0)
  | a::xs => add a (total xs)

def reachable (w : List Score) : Nat → List Score
  | 0 => [(0,0)]
  | n+1 => ((reachable w n).flatMap fun s => w.map (fun a => add a s)).dedup

theorem mem_reachable (w xs : List Score) (h : ∀ x ∈ xs, x ∈ w) :
    total xs ∈ reachable w xs.length := by
  induction xs with
  | nil => simp [total,reachable]
  | cons a xs ih =>
    have ha := h a (by simp)
    have htail := ih (fun x hx => h x (by simp [hx]))
    simp only [total,List.length_cons,reachable,List.mem_dedup,List.mem_flatMap,
      List.mem_map]
    exact ⟨total xs, htail, a, ha, rfl⟩

def inclusion (scale : Nat) (first rem : List Score) : Bool :=
  first.all fun a => rem.all fun s => decide (scale ≤ (add a s).1 → scale ≤ (add a s).2)

theorem certified_inclusion {M : Nat} {first regular : List Score} {n : Nat}
    (cert : inclusion M first (reachable regular n) = true)
    (a : Score) (ha : a ∈ first) (xs : List Score) (hl : xs.length = n)
    (hxs : ∀ x ∈ xs, x ∈ regular) :
    M ≤ (add a (total xs)).1 → M ≤ (add a (total xs)).2 := by
  have hr := mem_reachable regular xs hxs
  rw [hl] at hr
  unfold inclusion at cert
  have hc := List.all_eq_true.mp (List.all_eq_true.mp cert a ha) (total xs) hr
  exact of_decide_eq_true hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert5 : inclusion 180 special5 (reachable regular5 4) = true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert7 : inclusion 1260 special7 (reachable regular7 6) = true := by native_decide

theorem inclusion5 (a : Score) (ha : a ∈ special5) (xs : List Score)
    (hl : xs.length = 4) (hxs : ∀ x ∈ xs, x ∈ regular5) :
    180 ≤ (add a (total xs)).1 → 180 ≤ (add a (total xs)).2 :=
  certified_inclusion cert5 a ha xs hl hxs

theorem inclusion7 (a : Score) (ha : a ∈ special7) (xs : List Score)
    (hl : xs.length = 6) (hxs : ∀ x ∈ xs, x ∈ regular7) :
    1260 ≤ (add a (total xs)).1 → 1260 ≤ (add a (total xs)).2 :=
  certified_inclusion cert7 a ha xs hl hxs

theorem strict5 : ∃ a ∈ special5, ∃ xs : List Score, xs.length = 4 ∧
    (∀ x ∈ xs, x ∈ regular5) ∧
    (add a (total xs)).1 < 180 ∧ 180 ≤ (add a (total xs)).2 := by
  refine ⟨(36,40), by decide, [(36,35),(60,60),(45,45),(0,0)], rfl, ?_, by decide, by decide⟩
  simp [regular5]

theorem strict7 : ∃ a ∈ special7, ∃ xs : List Score, xs.length = 6 ∧
    (∀ x ∈ xs, x ∈ regular7) ∧
    (add a (total xs)).1 < 1260 ∧ 1260 ≤ (add a (total xs)).2 := by
  refine ⟨(180,210), by decide, [(630,630),(420,420),(0,0),(0,0),(0,0),(0,0)],
    rfl, ?_, by decide, by decide⟩
  simp [regular7]

end Hommel

namespace Hommel

open MeasureTheory Set
open scoped BigOperators

noncomputable section

/-- Represent a step calibrator by its nonnegative drops at the cutoffs. -/
def thresholdScore {Ω I J : Type*} [Fintype I] [Fintype J]
    (P : I → Ω → ℝ) (c : J → ℝ) (d : I → J → ℝ) (w : Ω) : ℝ :=
  ∑ i, ∑ j, if P i w ≤ c j then d i j else 0

/-- A finite measure models any dependence among the p-variables.
    The probability bound uses only the marginal cutoff inequalities. -/
theorem rejection_valid {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : I → Ω → ℝ)
    (hP : ∀ i, Measurable (P i)) (c : J → ℝ) (d : I → J → ℝ) (α : ℝ)
    (hd : ∀ i j, 0 ≤ d i j)
    (hm : ∀ i j, μ.real {w | P i w ≤ c j} ≤ c j)
    (budget : (∑ i, ∑ j, d i j * c j) ≤ α) :
    μ.real {w | 1 ≤ thresholdScore P c d w} ≤ α := by
  classical
  let cut (i : I) (j : J) : Set Ω := {w | P i w ≤ c j}
  have hc (i : I) (j : J) : MeasurableSet (cut i j) :=
    measurableSet_le (hP i) measurable_const
  let u (i : I) (j : J) : Ω → ℝ := (cut i j).indicator (fun _ => d i j)
  have hi (i : I) (j : J) : Integrable (u i j) μ :=
    (integrable_const _).indicator (hc i j)
  have hu (w : Ω) : thresholdScore P c d w = ∑ i, ∑ j, u i j w := by
    simp [thresholdScore, u, cut, Set.indicator_apply]
  have hint : Integrable (thresholdScore P c d) μ := by
    rw [show thresholdScore P c d = fun w => ∑ i, ∑ j, u i j w from funext hu]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hi i j
  have hnn : 0 ≤ᵐ[μ] thresholdScore P c d :=
    Filter.Eventually.of_forall fun w => by
      unfold thresholdScore
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs <;> simp [hd]
  have hterm (i : I) (j : J) : (∫ w, u i j w ∂μ) ≤ d i j * c j := by
    rw [show u i j = (cut i j).indicator (fun _ => d i j) from rfl,
      integral_indicator (hc i j)]
    simp only [setIntegral_const, smul_eq_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hm i j) (hd i j)
  have hbound : (∫ w, thresholdScore P c d w ∂μ) ≤ α := by
    simp_rw [hu]
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hi i j]
    apply le_trans ?_ budget
    apply Finset.sum_le_sum
    intro i _
    rw [integral_finset_sum _ fun j _ => hi i j]
    exact Finset.sum_le_sum fun j _ => hterm i j
  have hMarkov := mul_meas_ge_le_integral_of_nonneg hnn hint 1
  simpa using hMarkov.trans hbound

#print axioms inclusion5
#print axioms inclusion7
#print axioms strict5
#print axioms strict7
#print axioms rejection_valid

end
end Hommel

namespace Hommel

open MeasureTheory
open scoped BigOperators
noncomputable section

-- Drop sizes before division by the integer scale. The final entry is
-- the weight of the final nonzero bin.
def drops5 (special : Bool) (j : Fin 5) : ℝ :=
  if special then (![90,30,15,5,40] : Fin 5 → ℝ) j
  else (![90,30,15,10,35] : Fin 5 → ℝ) j

def drops7 (special : Bool) (j : Fin 7) : ℝ :=
  if special then (![630,210,105,63,42,0,210] : Fin 7 → ℝ) j
  else (![630,210,105,63,42,35,175] : Fin 7 → ℝ) j

lemma drop5_nonneg (special : Bool) (j : Fin 5) : 0 ≤ drops5 special j := by
  cases special <;> fin_cases j <;> norm_num [drops5, Matrix.cons_val]

lemma drop7_nonneg (special : Bool) (j : Fin 7) : 0 ≤ drops7 special j := by
  cases special <;> fin_cases j <;> norm_num [drops7, Matrix.cons_val]

theorem budget5 (α : ℝ) :
    (∑ i : Fin 5, ∑ j : Fin 5,
        (drops5 (i == 0) j / 180) * (α * (12/137) * (j.val + 1))) = α := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [drops5, Matrix.cons_val, Matrix.cons_val_two, Fin.ext_iff]
  ring

theorem budget7 (α : ℝ) :
    (∑ i : Fin 7, ∑ j : Fin 7,
        (drops7 (i == 0) j / 1260) * (α * (20/363) * (j.val + 1))) = α := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [drops7, Matrix.cons_val, Matrix.cons_val_two, Fin.ext_iff]
  ring

-- Concrete fixed-level validity on a general probability space.
theorem calibrated5 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Fin 5 → Ω → ℝ)
    (hP : ∀ i, Measurable (P i)) (α : ℝ)
    (hm : ∀ (i j : Fin 5), μ.real {w | P i w ≤ α*(12/137)*(j.val+1)} ≤
        α*(12/137)*(j.val+1)) :
    μ.real {w | 1 ≤ thresholdScore P (fun j : Fin 5 => α*(12/137)*(j.val+1))
      (fun i j => drops5 (i == 0) j / 180) w} ≤ α := by
  exact rejection_valid μ P hP _ _ α
    (fun i j => div_nonneg (drop5_nonneg (i == 0) j) (by norm_num)) hm (budget5 α).le

theorem calibrated7 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Fin 7 → Ω → ℝ)
    (hP : ∀ i, Measurable (P i)) (α : ℝ)
    (hm : ∀ (i j : Fin 7), μ.real {w | P i w ≤ α*(20/363)*(j.val+1)} ≤
        α*(20/363)*(j.val+1)) :
    μ.real {w | 1 ≤ thresholdScore P (fun j : Fin 7 => α*(20/363)*(j.val+1))
      (fun i j => drops7 (i == 0) j / 1260) w} ≤ α := by
  exact rejection_valid μ P hP _ _ α
    (fun i j => div_nonneg (drop7_nonneg (i == 0) j) (by norm_num)) hm (budget7 α).le

#print axioms calibrated5
#print axioms calibrated7

end
end Hommel

namespace Hommel

open MeasureTheory Set

/-- The level-infimum convention preserves validity for monotone rejection regions. -/
theorem infimum_valid {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (R : ℝ → Set Ω)
    (hmono : Monotone R) (hvalid : ∀ β ∈ Ioo (0:ℝ) 1, μ.real (R β) ≤ β)
    (α : ℝ) (hα : α ∈ Ioo (0:ℝ) 1) :
    μ.real {w | sInf (insert (1:ℝ) {β | β ∈ Ioo (0:ℝ) 1 ∧ w ∈ R β}) ≤ α} ≤ α := by
  let E := {w | sInf (insert (1:ℝ) {β | β ∈ Ioo (0:ℝ) 1 ∧ w ∈ R β}) ≤ α}
  change μ.real E ≤ α
  by_contra! h
  have h1 : μ.real E ≤ 1 := by
    simpa using (measureReal_mono (μ := μ) (show E ⊆ univ from subset_univ E))
  let β := (α + μ.real E)/2
  have hαβ : α < β := by dsimp [β]; linarith
  have hβE : β < μ.real E := by dsimp [β]; linarith
  have hβ : β ∈ Ioo (0:ℝ) 1 := ⟨hα.1.trans hαβ, hβE.trans_le h1⟩
  have hsub : E ⊆ R β := by
    intro w hw
    change sInf (insert (1:ℝ) {β | β ∈ Ioo (0:ℝ) 1 ∧ w ∈ R β}) ≤ α at hw
    have hn : (insert (1:ℝ) {β | β ∈ Ioo (0:ℝ) 1 ∧ w ∈ R β}).Nonempty :=
      ⟨1, mem_insert _ _⟩
    obtain ⟨b, hb, hlt⟩ := exists_lt_of_csInf_lt hn (hw.trans_lt hαβ)
    rcases hb with heq | hbin
    · exact False.elim ((not_lt_of_ge hβ.2.le) (heq ▸ hlt))
    · exact hmono hlt.le hbin.2
  exact (not_lt_of_ge ((measureReal_mono hsub).trans (hvalid β hβ))) hβE

#print axioms infimum_valid
end Hommel

namespace Hommel

open scoped BigOperators
noncomputable section

/-- The tail sums of the calibrated drops recover each modified bin score. -/
theorem drops_match5 (special : Bool) (b : Fin 6) :
    (∑ j : Fin 5, if b.val ≤ j.val then drops5 special j else 0) =
      ((if special then special5 else regular5).getD b.val (0,0)).2 := by
  cases special <;> fin_cases b <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
    norm_num [drops5, Matrix.cons_val, Matrix.cons_val_two, special5, regular5, List.getD]

theorem drops_match7 (special : Bool) (b : Fin 8) :
    (∑ j : Fin 7, if b.val ≤ j.val then drops7 special j else 0) =
      ((if special then special7 else regular7).getD b.val (0,0)).2 := by
  cases special <;> fin_cases b <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
    norm_num [drops7, Matrix.cons_val, Matrix.cons_val_two, special7, regular7, List.getD]

#print axioms drops_match5
#print axioms drops_match7

end
end Hommel
