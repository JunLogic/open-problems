import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter Topology
open scoped BigOperators

namespace WirelessFading

noncomputable def logDefect (p : ℝ) : ℝ := -Real.log (1 - p) - p

lemma logDefect_bounds {p : ℝ} (hp : 0 ≤ p) (hlt : p < 1) :
    p ^ 2 / 2 ≤ logDefect p ∧
    logDefect p ≤ p ^ 2 / 2 + p ^ 3 / (3 * (1 - p)) := by
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg hp).symm ▸ hlt)
  let term (i : ℕ) : ℝ := p ^ (i + 1) / ((i : ℝ) + 1)
  change HasSum term (-Real.log (1 - p)) at hlog
  have htail : Summable (fun i : ℕ => term (i + 2)) :=
    (summable_nat_add_iff 2).2 hlog.summable
  have hsplit := hlog.summable.sum_add_tsum_nat_add 2
  rw [hlog.tsum_eq] at hsplit
  have hprefix : (∑ i ∈ Finset.range 2, term i) = p + p ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ, term]
  rw [hprefix] at hsplit
  have hnonneg : 0 ≤ ∑' i : ℕ, term (i + 2) :=
    tsum_nonneg (fun i => by dsimp [term]; positivity)
  have hgeo := (summable_geometric_of_lt_one hp hlt).mul_left (p ^ 3 / 3)
  have hle : (∑' i : ℕ, term (i + 2)) ≤ p ^ 3 / (3 * (1 - p)) := by
    calc
      (∑' i : ℕ, term (i + 2)) ≤ ∑' i : ℕ, (p ^ 3 / 3) * p ^ i :=
        htail.tsum_le_tsum (fun i => by
          have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          have hden : (0 : ℝ) < i + 2 + 1 := by positivity
          simp only [term, Nat.cast_add, Nat.cast_ofNat]
          rw [show i + 2 + 1 = 3 + i by omega, pow_add]
          calc
            p ^ 3 * p ^ i / ((i : ℝ) + 2 + 1) ≤ p ^ 3 * p ^ i / 3 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
            _ = p ^ 3 / 3 * p ^ i := by ring) hgeo
      _ = _ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hp hlt]
        field_simp [ne_of_gt (sub_pos.mpr hlt)]
  unfold logDefect
  exact ⟨by linarith, by linarith⟩

/-- Product of the probabilities of no detections, with the quadratic log remainder. -/
theorem void_product {ι : Type*} (p : ι → ℝ) (m : ℝ)
    (hm : 0 ≤ m) (hm1 : m < 1) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ m)
    (hps : Summable p) :
    let mean := ∑' i, p i
    let q := ∑' i, p i ^ 2
    let D := ∑' i, logDefect (p i)
    HasProd (fun i => 1 - p i) (Real.exp (-mean - D)) ∧
      q / 2 ≤ D ∧ D ≤ q / 2 + m * q / (3 * (1 - m)) := by
  dsimp
  let C := 1 / 2 + m / (3 * (1 - m))
  have hden : 0 < 3 * (1 - m) := mul_pos (by norm_num) (sub_pos.mpr hm1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsq : Summable (fun i => p i ^ 2) :=
    hps.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => by
      have h := hp i
      nlinarith [mul_nonneg h.1 (show 0 ≤ 1 - p i by linarith)])
  have hb (i : ι) : p i ^ 2 / 2 ≤ logDefect (p i) ∧
      logDefect (p i) ≤ C * p i ^ 2 := by
    have h := hp i
    have hlocal := logDefect_bounds h.1 (h.2.trans_lt hm1)
    refine ⟨hlocal.1, hlocal.2.trans ?_⟩
    calc
      p i ^ 2 / 2 + p i ^ 3 / (3 * (1 - p i)) ≤
          p i ^ 2 / 2 + m * p i ^ 2 / (3 * (1 - m)) := by
        have hnum : p i ^ 3 ≤ m * p i ^ 2 := by
          simpa [pow_succ, mul_comm] using mul_le_mul_of_nonneg_right h.2 (sq_nonneg (p i))
        apply add_le_add_left
        have hdenSite : 0 ≤ 3 * (1 - p i) := mul_nonneg (by norm_num)
          (sub_nonneg.mpr (h.2.trans hm1.le))
        exact (div_le_div_of_nonneg_right hnum hdenSite).trans
          (div_le_div_of_nonneg_left (by positivity) hden (by linarith [h.2]))
      _ = C * p i ^ 2 := by dsimp [C]; ring
  have hds : Summable (fun i => logDefect (p i)) :=
    (hsq.mul_left C).of_nonneg_of_le (fun i => (by positivity : 0 ≤ p i ^ 2 / 2).trans (hb i).1)
      (fun i => (hb i).2)
  have hlower := (hsq.div_const (2 : ℝ)).tsum_le_tsum (fun i => (hb i).1) hds
  have hupper := hds.tsum_le_tsum (fun i => (hb i).2) (hsq.mul_left C)
  rw [tsum_div_const] at hlower
  rw [tsum_mul_left] at hupper
  refine ⟨?_, hlower, hupper.trans_eq (by dsimp [C]; ring)⟩
  have hlog := (hps.hasSum.neg.sub hds.hasSum).rexp
  refine hlog.congr_fun fun i => ?_
  symm
  change Real.exp (-p i - logDefect (p i)) = 1 - p i
  rw [show -p i - logDefect (p i) = Real.log (1 - p i) by unfold logDefect; ring]
  exact Real.exp_log (by linarith [(hp i).2])

/-- Quadratic remainder when the log void deficit is converted to a probability. -/
theorem exp_void_remainder {D : ℝ} (hD : 0 ≤ D) :
    D - D ^ 2 / 2 ≤ 1 - Real.exp (-D) ∧ 1 - Real.exp (-D) ≤ D := by
  have hquad : 1 + D + D ^ 2 / 2 ≤ Real.exp D :=
    Real.quadratic_le_exp_of_nonneg hD
  have hpoly : 0 ≤ 1 - D + D ^ 2 / 2 := by nlinarith [sq_nonneg (D - 1)]
  have hprod : 1 ≤ (1 - D + D ^ 2 / 2) * Real.exp D := by
    calc
      1 ≤ (1 - D + D ^ 2 / 2) * (1 + D + D ^ 2 / 2) := by
        nlinarith [sq_nonneg (D ^ 2)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hquad hpoly
  have hinv : Real.exp (-D) ≤ 1 - D + D ^ 2 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact (div_le_iff₀ (Real.exp_pos _)).2 hprod
  exact ⟨by linarith, by linarith [Real.add_one_le_exp (-D)]⟩

/-- Pointwise convergence of the mean curves gives convergence of the exact
scale calibrations by bracketing the limiting positive scale. -/
theorem exact_calibration_limit {M : ℝ → ℝ → ℝ} {limitMean scale : ℝ → ℝ}
    {target c₀ : ℝ} (hMono : ∀ s, MonotoneOn (M s) (Set.Ioi 0))
    (hScale : ∀ s, 0 < scale s) (hcal : ∀ s, M s (scale s) = target)
    (hlim : ∀ u, 0 < u → Tendsto (fun s => M s u) atTop (𝓝 (limitMean u)))
    (hinc : StrictMonoOn limitMean (Set.Ioi 0)) (hc₀ : 0 < c₀)
    (htarget : limitMean c₀ = target) :
    Tendsto scale atTop (𝓝 c₀) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨u, hxu, huc⟩ := exists_between (max_lt hx hc₀)
    have hu : 0 < u := (le_max_right x 0).trans_lt hxu
    have hlt : limitMean u < target := htarget ▸ hinc hu hc₀ huc
    filter_upwards [(hlim u hu).eventually_lt_const hlt] with s hs
    have hus : u < scale s := by
      by_contra! hle
      have h := hMono s (hScale s) hu hle
      rw [hcal s] at h
      exact (not_lt_of_ge h) hs
    exact (le_max_left x 0).trans_lt (hxu.trans hus)
  · intro x hx
    have hpos : 0 < x := hc₀.trans hx
    have hlt : target < limitMean x := htarget ▸ hinc hc₀ hpos hx
    filter_upwards [(hlim x hpos).eventually_const_lt hlt] with s hs
    by_contra! hle
    have h := hMono s hpos (hScale s) hle
    rw [hcal s] at h
    exact (not_lt_of_ge h) hs

/-- The exact exponential and Gaussian envelopes alone imply a vanishing
distance ratio. The model-specific derivation of these envelopes is in the note. -/
theorem calibrated_error_ratio {L W : ℝ → ℝ} {a b C c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C)
    (hL : ∀ᶠ s : ℝ in atTop, 0 ≤ L s ∧ L s ≤ C * Real.exp (-a * s ^ 2) / s)
    (hW : ∀ᶠ s : ℝ in atTop, c * Real.exp (-b * s) ≤ W s) :
    Tendsto (fun s => L s / W s) atTop (𝓝 0) := by
  have hlinear : Tendsto (fun s : ℝ => -(a / 2) * s) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  have hquad : ∀ᶠ s : ℝ in atTop, -a * s ^ 2 + b * s ≤ -(a / 2) * s := by
    filter_upwards [eventually_ge_atTop (max 1 (2 * b / a + 1))] with s hs
    have hs₁ : 1 ≤ s := (le_max_left _ _).trans hs
    have hs₂ : 2 * b / a + 1 ≤ s := (le_max_right _ _).trans hs
    have hmul := (div_le_iff₀ ha).1 (show 2 * b / a ≤ s - 1 by linarith)
    nlinarith [mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ a / 2 * s - b - a / 2 by linarith),
      mul_nonneg (show 0 ≤ s - 1 by linarith) (show 0 ≤ a / 2 * s by positivity)]
  have hzero : Tendsto (fun s : ℝ => (C / c) * Real.exp (-(a / 2) * s)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp hlinear).const_mul (C / c)
  refine squeeze_zero' ?_ ?_ hzero
  · filter_upwards [hL, hW] with s hl hw
    exact div_nonneg hl.1 ((mul_pos hc (Real.exp_pos _)).le.trans hw)
  · filter_upwards [hL, hW, hquad, eventually_ge_atTop (1 : ℝ)] with s hl hw hq hs
    have hs0 : 0 < s := by linarith
    have hpos := mul_pos hc (Real.exp_pos (-b * s))
    have hnum : 0 ≤ C * Real.exp (-a * s ^ 2) := by positivity
    calc
      L s / W s ≤ (C * Real.exp (-a * s ^ 2) / s) / (c * Real.exp (-b * s)) := by
        exact div_le_div_of_nonneg_right hl.2 (hpos.le.trans hw) |>.trans
          (div_le_div_of_nonneg_left (div_nonneg hnum hs0.le) hpos hw)
      _ ≤ (C * Real.exp (-a * s ^ 2)) / (c * Real.exp (-b * s)) :=
        div_le_div_of_nonneg_right (div_le_self hnum hs) hpos.le
      _ = (C / c) * Real.exp (-a * s ^ 2 + b * s) := by
        rw [Real.exp_add, show b * s = -(-b * s) by ring, Real.exp_neg]
        ring
      _ ≤ (C / c) * Real.exp (-(a / 2) * s) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (div_nonneg hC hc.le)

#print axioms void_product
#print axioms exp_void_remainder
#print axioms exact_calibration_limit
#print axioms calibrated_error_ratio

end WirelessFading
