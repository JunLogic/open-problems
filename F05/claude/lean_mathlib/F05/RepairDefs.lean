import F05.Imports
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# One-step repair: definitions and bookkeeping

A table `p : ι → Fin N → ℝ` has rows `ι` (histories / augmented states) and columns the
next-price grid `y 0 < y 1 < ⋯ < y (N-1)` (we take `y : ℕ → ℝ` strictly monotone).
-/

open Finset

namespace F05.Repair

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

abbrev Table (ι : Type*) (N : ℕ) := ι → Fin N → ℝ

def rowTot (p : Table ι N) (i : ι) : ℝ := ∑ j, p i j
def colTot (p : Table ι N) (j : Fin N) : ℝ := ∑ i, p i j
def moment (y : ℕ → ℝ) (p : Table ι N) (i : ι) : ℝ := ∑ j, p i j * y j
/-- unnormalised martingale defect of row `i` relative to its quoted mean `s i` -/
def defect (y : ℕ → ℝ) (s : ι → ℝ) (p : Table ι N) (i : ι) : ℝ := ∑ j, p i j * (y j - s i)
/-- `D(p) = ∑ |d_i|` -/
def totDefect (y : ℕ → ℝ) (s : ι → ℝ) (p : Table ι N) : ℝ := ∑ i, |defect y s p i|
/-- `‖p - q‖₁ = 2 TV(p,q)` -/
def l1 (p q : Table ι N) : ℝ := ∑ i, ∑ j, |p i j - q i j|
/-- `ℒ(G) = ∑ 1/(adjacent gaps)` -/
noncomputable def gridCost (y : ℕ → ℝ) (N : ℕ) : ℝ := ∑ v ∈ Ico 1 N, 1 / (y v - y (v - 1))

/-- reciprocal gap from `v` down to the next lower point of `U` (zero at the bottom of `U`) -/
noncomputable def gapInv (y : ℕ → ℝ) (U : Finset (Fin N)) (v : Fin N) : ℝ :=
  if h : (U.filter (· < v)).Nonempty then 1 / (y v - y ((U.filter (· < v)).max' h)) else 0

/-- `ℒ(U) = ∑ 1/(adjacent gaps of U)`, for the points `y ∘ U` -/
noncomputable def supCost (y : ℕ → ℝ) (U : Finset (Fin N)) : ℝ := ∑ v ∈ U, gapInv y U v

/-- `ℒ(supp ν)`: the paper's `ℒ(G_{t+1})` -/
noncomputable def suppCost (y : ℕ → ℝ) (ν : Fin N → ℝ) : ℝ :=
  supCost y (Finset.univ.filter (fun j => 0 < ν j))

lemma gapInv_nonneg {y : ℕ → ℝ} (hy : StrictMono y) (U : Finset (Fin N)) (v : Fin N) :
    0 ≤ gapInv y U v := by
  unfold gapInv
  split_ifs with h
  · have hm := Finset.max'_mem _ h
    rw [Finset.mem_filter] at hm
    have : y ((U.filter (· < v)).max' h) < y v := hy (Fin.lt_def.mp hm.2)
    have : 0 < y v - y ((U.filter (· < v)).max' h) := by linarith
    positivity
  · exact le_refl _

lemma suppCost_nonneg {y : ℕ → ℝ} (hy : StrictMono y) (ν : Fin N → ℝ) : 0 ≤ suppCost y ν := by
  unfold suppCost supCost
  exact Finset.sum_nonneg fun v _ => gapInv_nonneg hy _ v

/-- same row and column totals, nonnegative -/
structure Admissible (w : ι → ℝ) (ν : Fin N → ℝ) (q : Table ι N) : Prop where
  nonneg : ∀ i j, 0 ≤ q i j
  row : ∀ i, rowTot q i = w i
  col : ∀ j, colTot q j = ν j

/-- admissible and every row has its quoted mean: a martingale table -/
structure Feasible (y : ℕ → ℝ) (s : ι → ℝ) (w : ι → ℝ) (ν : Fin N → ℝ) (q : Table ι N) : Prop
    extends Admissible w ν q where
  mart : ∀ i, defect y s q i = 0

lemma defect_eq (y : ℕ → ℝ) (s : ι → ℝ) (p : Table ι N) (i : ι) :
    defect y s p i = moment y p i - s i * rowTot p i := by
  rw [defect, moment, rowTot, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1; ext j; ring

lemma sum_moment (y : ℕ → ℝ) (p : Table ι N) :
    ∑ i, moment y p i = ∑ j, colTot p j * y j := by
  simp only [moment, colTot, Finset.sum_mul]
  exact Finset.sum_comm

lemma gridCost_nonneg {y : ℕ → ℝ} (hy : StrictMono y) (N : ℕ) : 0 ≤ gridCost y N := by
  apply Finset.sum_nonneg
  intro v hv
  rw [Finset.mem_Ico] at hv
  have : y (v - 1) < y v := hy (by omega)
  have : 0 < y v - y (v-1) := by linarith
  positivity

/-- Equal column totals and quoted means: the signed defects sum to zero. -/
lemma sum_defect_zero {y : ℕ → ℝ} {s w : ι → ℝ} {ν : Fin N → ℝ} {q f : Table ι N}
    (hq : Admissible w ν q) (hf : Feasible y s w ν f) : ∑ i, defect y s q i = 0 := by
  have h1 : ∑ i, defect y s q i = ∑ j, ν j * y j - ∑ i, s i * w i := by
    simp only [defect_eq, Finset.sum_sub_distrib, sum_moment, hq.col, hq.row]
  have h2 : ∑ i, defect y s f i = ∑ j, ν j * y j - ∑ i, s i * w i := by
    simp only [defect_eq, Finset.sum_sub_distrib, sum_moment, hf.col, hf.row]
  rw [h1, ← h2]
  simp [hf.mart]

/-! ## Elementary exchanges -/

def bump (a : ι) (l : Fin N) (c : ℝ) (i : ι) (j : Fin N) : ℝ := if i = a ∧ j = l then c else 0

lemma bump_row (a : ι) (l : Fin N) (c : ℝ) (i : ι) :
    ∑ j, bump a l c i j = if i = a then c else 0 := by
  by_cases h : i = a <;> simp [bump, h]

lemma bump_col (a : ι) (l : Fin N) (c : ℝ) (j : Fin N) :
    ∑ i, bump a l c i j = if j = l then c else 0 := by
  by_cases h : j = l <;> simp [bump, h]

lemma bump_mom (y : ℕ → ℝ) (a : ι) (l : Fin N) (c : ℝ) (i : ι) :
    ∑ j, bump a l c i j * y j = if i = a then c * y l else 0 := by
  by_cases h : i = a <;> simp [bump, h]

lemma bump_abs (a : ι) (l : Fin N) (c : ℝ) :
    ∑ i, ∑ j, |bump a l c i j| = |c| := by
  simp only [bump, apply_ite (fun x : ℝ => |x|), abs_zero, ite_and]
  simp [Finset.sum_ite_eq']

lemma bump_nonneg {c : ℝ} (hc : 0 ≤ c) (a : ι) (l : Fin N) (i : ι) (j : Fin N) :
    0 ≤ bump a l c i j := by
  unfold bump; split_ifs <;> linarith

lemma bump_le {c : ℝ} (hc : 0 ≤ c) (a : ι) (l : Fin N) (i : ι) (j : Fin N) :
    bump a l c i j ≤ c := by
  unfold bump; split_ifs <;> linarith

/-- Row `a` gives mass `c` at column `h` and takes mass `c` at column `l`;
row `b` does the opposite. -/
def exch (a b : ι) (h l : Fin N) (c : ℝ) (i : ι) (j : Fin N) : ℝ :=
  bump a l c i j - bump a h c i j + bump b h c i j - bump b l c i j

lemma exch_row (a b : ι) (h l : Fin N) (c : ℝ) (i : ι) : ∑ j, exch a b h l c i j = 0 := by
  simp only [exch, Finset.sum_add_distrib, Finset.sum_sub_distrib, bump_row]; ring

lemma exch_col (a b : ι) (h l : Fin N) (c : ℝ) (j : Fin N) : ∑ i, exch a b h l c i j = 0 := by
  simp only [exch, Finset.sum_add_distrib, Finset.sum_sub_distrib, bump_col]; ring

lemma exch_mom (y : ℕ → ℝ) (a b : ι) (h l : Fin N) (c : ℝ) (i : ι) :
    ∑ j, exch a b h l c i j * y j =
      (if i = b then c * (y h - y l) else 0) - (if i = a then c * (y h - y l) else 0) := by
  simp only [exch, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, bump_mom]
  split_ifs <;> ring

lemma exch_abs (a b : ι) (h l : Fin N) {c : ℝ} (hc : 0 ≤ c) :
    ∑ i, ∑ j, |exch a b h l c i j| ≤ 4 * c := by
  have key : ∀ i j, |exch a b h l c i j| ≤ |bump a l c i j| + |bump a h c i j| +
      |bump b h c i j| + |bump b l c i j| := by
    intro i j
    unfold exch
    calc _ ≤ |bump a l c i j - bump a h c i j + bump b h c i j| + |bump b l c i j| := abs_sub _ _
      _ ≤ |bump a l c i j - bump a h c i j| + |bump b h c i j| + |bump b l c i j| := by
          gcongr; exact abs_add_le _ _
      _ ≤ _ := by gcongr; exact abs_sub _ _
  calc _ ≤ ∑ i, ∑ j, (|bump a l c i j| + |bump a h c i j| + |bump b h c i j| + |bump b l c i j|) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    _ = 4 * c := by
        simp only [Finset.sum_add_distrib, bump_abs, abs_of_nonneg hc]; ring

lemma exch_lower (a b : ι) (h l : Fin N) {c : ℝ} (hc : 0 ≤ c) (i : ι) (j : Fin N) :
    -(2 * c) ≤ exch a b h l c i j := by
  unfold exch
  linarith [bump_nonneg hc a l i j, bump_le hc a h i j, bump_nonneg hc b h i j, bump_le hc b l i j]

/-- An exchange only debits the cells `(a,h)` and `(b,l)`. -/
lemma exch_nonneg_off (a b : ι) (h l : Fin N) {c : ℝ} (hc : 0 ≤ c) (i : ι) (j : Fin N)
    (h1 : ¬ (i = a ∧ j = h)) (h2 : ¬ (i = b ∧ j = l)) : 0 ≤ exch a b h l c i j := by
  unfold exch
  have e1 : bump a h c i j = 0 := by simp [bump, h1]
  have e2 : bump b l c i j = 0 := by simp [bump, h2]
  rw [e1, e2]
  linarith [bump_nonneg hc a l i j, bump_nonneg hc b h i j]

end F05.Repair
