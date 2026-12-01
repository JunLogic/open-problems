import F05.RepairDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! The two-date arithmetic Asian call and the binary sharpness family of F05. -/

open Finset

namespace F05.Repair

noncomputable section

/-- The positive part of the arithmetic average minus the strike. -/
def twoDateCall (K x y : ℝ) : ℝ := max ((x + y) / 2 - K) 0

/-- Expectation on the product of the labelled first grid and the terminal grid. -/
def twoDatePrice {ι : Type*} [Fintype ι] {N : ℕ}
    (y : ℕ → ℝ) (s : ι → ℝ) (K : ℝ) (p : Table ι N) : ℝ :=
  ∑ i, ∑ j, p i j * twoDateCall K (s i) (y j)

def binarySource (e : ℝ) (i : Fin 2) : ℝ := if i = 0 then e else 1 - e

def binaryTerminal (j : ℕ) : ℝ := j

def binaryMatching : Table (Fin 2) 2 := fun i j => if i = j then 1 / 2 else 0

def binaryMartingale (e : ℝ) : Table (Fin 2) 2 :=
  fun i j => if i = j then (1 - e) / 2 else e / 2

private lemma binary_call_values {e : ℝ} (he : 0 < e) (hh : e < 1 / 2) :
    twoDateCall (1 / 2) (binarySource e 0) (binaryTerminal 0) = 0 ∧
    twoDateCall (1 / 2) (binarySource e 0) (binaryTerminal 1) = e / 2 ∧
    twoDateCall (1 / 2) (binarySource e 1) (binaryTerminal 0) = 0 ∧
    twoDateCall (1 / 2) (binarySource e 1) (binaryTerminal 1) = (1 - e) / 2 := by
  have h01 : 0 ≤ (e + 1) / 2 - 1 / 2 := by linarith
  have h11 : 0 ≤ (1 - e + 1) / 2 - 1 / 2 := by linarith
  norm_num [twoDateCall, binarySource, binaryTerminal]
  rw [max_eq_left h01, max_eq_left h11]
  exact ⟨by linarith, by ring, by linarith, by ring⟩

/-- The binary quotes, uniqueness of the martingale, and the exact signed price ratio. -/
theorem two_date_binary_certificate (e : ℝ) (he : 0 < e) (hh : e < 1 / 2) :
    StrictMono (binarySource e) ∧ StrictMono binaryTerminal ∧
    Admissible (fun _ => 1 / 2) (fun _ => 1 / 2) binaryMatching ∧
    (∀ q : Table (Fin 2) 2,
      Feasible binaryTerminal (binarySource e) (fun _ => 1 / 2) (fun _ => 1 / 2) q ↔
        q = binaryMartingale e) ∧
    totDefect binaryTerminal (binarySource e) binaryMatching = e ∧
    (twoDatePrice binaryTerminal (binarySource e) (1 / 2) binaryMatching -
      twoDatePrice binaryTerminal (binarySource e) (1 / 2) (binaryMartingale e)) /
      totDefect binaryTerminal (binarySource e) binaryMatching = (1 - 2 * e) / 4 := by
  have hP : Admissible (fun _ => 1 / 2) (fun _ => 1 / 2) binaryMatching := by
    constructor
    · intro i j
      unfold binaryMatching
      split_ifs <;> norm_num
    · intro i
      fin_cases i <;> norm_num [rowTot, binaryMatching, Fin.sum_univ_two]
    · intro j
      fin_cases j <;> norm_num [colTot, binaryMatching, Fin.sum_univ_two]
  have hQ : Feasible binaryTerminal (binarySource e)
      (fun _ => 1 / 2) (fun _ => 1 / 2) (binaryMartingale e) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i j
      unfold binaryMartingale
      split_ifs <;> linarith
    · intro i
      fin_cases i <;> norm_num [rowTot, binaryMartingale, Fin.sum_univ_two] <;> ring
    · intro j
      fin_cases j <;> norm_num [colTot, binaryMartingale, Fin.sum_univ_two] <;> ring
    · intro i
      fin_cases i <;>
        norm_num [defect, binaryTerminal, binarySource, binaryMartingale, Fin.sum_univ_two] <;> ring
  have hD : totDefect binaryTerminal (binarySource e) binaryMatching = e := by
    norm_num [totDefect, defect, binaryTerminal, binarySource, binaryMatching, Fin.sum_univ_two]
    simp [abs_of_nonneg he.le]
    ring
  refine ⟨?_, ?_, hP, ?_, hD, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    norm_num [binarySource]
    linarith
  · intro i j hij
    change (i : ℝ) < (j : ℝ)
    exact_mod_cast hij
  · intro q
    constructor
    · intro hq
      have hr0 := hq.row 0
      have hr1 := hq.row 1
      have hm0 := hq.mart 0
      have hm1 := hq.mart 1
      rw [defect_eq, hq.row] at hm0 hm1
      norm_num [rowTot, moment, binarySource, binaryTerminal, Fin.sum_univ_two] at hr0 hr1 hm0 hm1
      funext i j
      fin_cases i <;> fin_cases j <;> norm_num [binaryMartingale] <;> linarith
    · rintro rfl
      exact hQ
  · rcases binary_call_values he hh with ⟨h00, h01, h10, h11⟩
    rw [hD]
    norm_num [twoDatePrice, Fin.sum_univ_two, h00, h01, h10, h11, binaryMatching, binaryMartingale]
    field_simp [he.ne']
    ring

/-- Every coefficient strictly below 1/4 fails on a feasible binary probability table. -/
theorem two_date_no_smaller_coefficient (c : ℝ) (hc : c < 1 / 4) :
    ∃ e : ℝ, 0 < e ∧ e < 1 / 2 ∧
      Admissible (fun _ => 1 / 2) (fun _ => 1 / 2) binaryMatching ∧
      (∑ i, rowTot binaryMatching i) = 1 ∧
      Feasible binaryTerminal (binarySource e) (fun _ => 1 / 2) (fun _ => 1 / 2)
        (binaryMartingale e) ∧
      ∀ q : Table (Fin 2) 2,
        Feasible binaryTerminal (binarySource e) (fun _ => 1 / 2) (fun _ => 1 / 2) q →
          c * totDefect binaryTerminal (binarySource e) binaryMatching <
            twoDatePrice binaryTerminal (binarySource e) (1 / 2) binaryMatching -
              twoDatePrice binaryTerminal (binarySource e) (1 / 2) q := by
  let e := min (1 / 4) (1 / 4 - c)
  have he : 0 < e := lt_min (by norm_num) (sub_pos.mpr hc)
  have hh : e < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hsmall : e ≤ 1 / 4 - c := min_le_right _ _
  obtain ⟨_, _, hP, hQ, hD, hratio⟩ := two_date_binary_certificate e he hh
  refine ⟨e, he, hh, hP, by simp [hP.row], (hQ _).2 rfl, ?_⟩
  intro q hq
  rw [(hQ q).1 hq]
  apply (lt_div_iff₀ (hD.symm ▸ he)).mp
  rw [hratio]
  linarith

#check two_date_binary_certificate
#print axioms two_date_binary_certificate
#check two_date_no_smaller_coefficient
#print axioms two_date_no_smaller_coefficient

end

end F05.Repair
