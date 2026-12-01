import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace LarsenElevator

/-- Each completed trip removes a selected floor, and no new relevant
floor can appear. A relevant floor has unserved work in the quiet block
or a waiting passenger older than the tag. -/
theorem tripCount {Floor : Type*} [DecidableEq Floor]
    (pending : ℕ → Finset Floor) (target : ℕ → Floor) (k : ℕ)
    (selected : ∀ j < k, target j ∈ pending j)
    (cleared : ∀ j < k, pending (j + 1) ⊆ (pending j).erase (target j)) :
    k + (pending k).card ≤ (pending 0).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have before := ih (fun j hj => selected j (by omega))
      (fun j hj => cleared j (by omega))
    have step := Finset.card_le_card (cleared k (by omega))
    rw [Finset.card_erase_of_mem (selected k (by omega))] at step
    have present := Finset.card_pos.mpr ⟨target k, selected k (by omega)⟩
    omega

private theorem spentAtMost (tripTime : ℕ → ℝ) (k : ℕ) (B : ℝ)
    (bounded : ∀ j < k, tripTime j ≤ B) :
    (∑ j ∈ Finset.range k, tripTime j) ≤ (k : ℝ) * B := by
  calc
    _ ≤ ∑ _j ∈ Finset.range k, B :=
      Finset.sum_le_sum (fun j hj => bounded j (Finset.mem_range.mp hj))
    _ = _ := by simp

/-- With no arrivals during a block, the residual trip and subsequent
floor-clearing trips use at most (N+1)B time. -/
theorem quietBlockTime {N : ℕ}
    (pending : ℕ → Finset (Fin N)) (target : ℕ → Fin N)
    (k : ℕ) (B residual : ℝ) (tripTime : ℕ → ℝ)
    (hB : 0 ≤ B) (remaining : residual ≤ B)
    (bounded : ∀ j < k, tripTime j ≤ B)
    (selected : ∀ j < k, target j ∈ pending j)
    (cleared : ∀ j < k, pending (j + 1) ⊆ (pending j).erase (target j)) :
    residual + (∑ j ∈ Finset.range k, tripTime j) ≤ ((N : ℝ) + 1) * B := by
  have hk := tripCount pending target k selected cleared
  have hN := Finset.card_le_univ (pending 0)
  simp only [Fintype.card_fin] at hN
  have hcount : (k : ℝ) ≤ (N : ℝ) := by
    have : k ≤ N := by omega
    exact_mod_cast this
  have htime := (spentAtMost tripTime k B bounded).trans
    (mul_le_mul_of_nonneg_right hcount hB)
  linarith

/-- For a tag missed by the current trip, charge only older floors other
than its own. The last offset can be pickup time or delivery time. -/
theorem taggedTime {N : ℕ} (tagFloor : Fin N)
    (pending : ℕ → Finset (Fin N)) (target : ℕ → Fin N)
    (k : ℕ) (B residual pickup delivery : ℝ) (tripTime : ℕ → ℝ)
    (hB : 0 ≤ B) (remaining : residual ≤ B)
    (pickupFirst : pickup ≤ delivery) (lastTrip : delivery ≤ B)
    (tagAbsent : tagFloor ∉ pending 0)
    (bounded : ∀ j < k, tripTime j ≤ B)
    (selected : ∀ j < k, target j ∈ pending j)
    (cleared : ∀ j < k, pending (j + 1) ⊆ (pending j).erase (target j)) :
    residual + (∑ j ∈ Finset.range k, tripTime j) + pickup ≤
        residual + (∑ j ∈ Finset.range k, tripTime j) + delivery ∧
    residual + (∑ j ∈ Finset.range k, tripTime j) + delivery ≤
        ((N : ℝ) + 1) * B := by
  have hk := tripCount pending target k selected cleared
  have hN := Finset.card_le_univ (insert tagFloor (pending 0))
  rw [Finset.card_insert_of_not_mem tagAbsent, Fintype.card_fin] at hN
  have hcount : (k : ℝ) + 1 ≤ (N : ℝ) := by
    have : k + 1 ≤ N := by omega
    exact_mod_cast this
  have hmul := mul_le_mul_of_nonneg_right hcount hB
  have htime := spentAtMost tripTime k B bounded
  rw [add_mul, one_mul] at hmul
  exact ⟨by linarith, by linarith⟩

/-- A one-block survival factor gives the corresponding geometric tail. -/
theorem geometricTail (survival : ℕ → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (initial : survival 0 ≤ 1)
    (step : ∀ k, survival (k + 1) ≤ survival k * q) :
    ∀ k, survival k ≤ q ^ k := by
  intro k
  induction k with
  | zero => simpa using initial
  | succ k ih =>
    rw [pow_succ]
    exact (step k).trans (mul_le_mul_of_nonneg_right ih hq)

#print axioms tripCount
#print axioms quietBlockTime
#print axioms taggedTime
#print axioms geometricTail

end LarsenElevator
