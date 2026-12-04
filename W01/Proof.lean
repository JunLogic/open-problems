import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Poisson
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

open Filter Topology MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal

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

/-- Exact calibration for a summable profile of continuous strictly
increasing site detection probabilities. The large-scale endpoint
follows by testing arbitrarily large finite sets of transmitters. -/
theorem exact_calibration_exists_unique {ι : Type*} [Infinite ι]
    (p : ι → ℝ → ℝ) {target : ℝ} (hTarget : 0 < target)
    (hzero : ∀ i, p i 0 = 0)
    (hcont : ∀ i, ContinuousOn (p i) (Ici 0))
    (hmono : ∀ i, StrictMonoOn (p i) (Ici 0))
    (hsum : ∀ c, 0 ≤ c → Summable (fun i => p i c))
    (hlim : ∀ i, Tendsto (p i) atTop (𝓝 1)) :
    ∃! c : ℝ, 0 < c ∧ (∑' i, p i c) = target := by
  let M (c : ℝ) := ∑' i, p i c
  have hpos (i : ι) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ p i c := by
    simpa [hzero i] using (hmono i).monotoneOn (left_mem_Ici : (0 : ℝ) ∈ Ici 0) hc hc
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * target)
  obtain ⟨S, hS⟩ := Finset.exists_card_eq (α := ι) n
  have hhalf : ∀ᶠ c in atTop, ∀ i ∈ S, (1 / 2 : ℝ) ≤ p i c := by
    exact (Filter.eventually_all_finset S).2
      (fun i _ => ((hlim i).eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)).mono
        (fun _ h => h.le))
  obtain ⟨b, hb, hbig⟩ := (eventually_gt_atTop (0 : ℝ)).and hhalf |>.exists
  have hM0 : M 0 = 0 := by simp [M, hzero]
  have hMb : target < M b := by
    calc
      target < (S.card : ℝ) * (1 / 2) := by rw [hS]; linarith
      _ = ∑ _i ∈ S, (1 / 2 : ℝ) := by simp
      _ ≤ ∑ i ∈ S, p i b := Finset.sum_le_sum hbig
      _ ≤ M b := (hsum b hb.le).sum_le_tsum S (fun i _ => hpos i hb.le)
  have hMC : ContinuousOn M (Icc 0 b) := by
    apply continuousOn_tsum (fun i => (hcont i).mono (fun _ h => h.1)) (hsum b hb.le)
    intro i c hc
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos i hc.1)]
    exact (hmono i).monotoneOn hc.1 hb.le hc.2
  have ht : target ∈ Icc (M 0) (M b) := ⟨by rw [hM0]; exact hTarget.le, hMb.le⟩
  obtain ⟨c, hc, hct⟩ := intermediate_value_Icc hb.le hMC ht
  have hc0 : 0 < c := by
    rcases hc.1.eq_or_lt with he | h
    · rw [← he, hM0] at hct
      linarith
    · exact h
  let i : ι := Classical.choice (inferInstance : Nonempty ι)
  have hStrict : StrictMonoOn M (Ici 0) := by
    intro a ha b' hb' hab
    exact (hsum a ha).tsum_lt_tsum (fun j => (hmono j).monotoneOn ha hb' hab.le)
      (hmono i ha hb' hab) (hsum b' hb')
  refine ⟨c, ⟨hc0, hct⟩, ?_⟩
  intro d hd
  exact hStrict.injOn hd.1.le hc0.le (hd.2.trans hct.symm)

#print axioms exact_calibration_exists_unique

/-! ## Geometry of the translated square lattice -/

abbrev Site := Fin 2 → ℤ
abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def siteCenter (z : Site) : Plane := fun i => (z i : ℝ) + 1 / 2

noncomputable def cellRadius : ℝ := Real.sqrt (1 / 2)

def cell (z : Site) : Set Plane :=
  {x | ∀ i, (z i : ℝ) ≤ x i ∧ x i < (z i : ℝ) + 1}

private lemma cell_preimage (z : Site) :
    cell z = WithLp.equiv 2 (Fin 2 → ℝ) ⁻¹'
      Set.pi univ (fun i => Ico (z i : ℝ) ((z i : ℝ) + 1)) := by
  ext x
  simp [cell, Set.mem_pi]

private lemma cell_measurable (z : Site) : MeasurableSet (cell z) := by
  rw [cell_preimage]
  exact (MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ico)).preimage
    (PiLp.volume_preserving_equiv (Fin 2)).measurable

private lemma cell_volume (z : Site) : volume (cell z) = 1 := by
  rw [cell_preimage, (PiLp.volume_preserving_equiv (Fin 2)).measure_preimage
    (MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ico)).nullMeasurableSet]
  simp [Real.volume_pi_Ico]

private lemma cell_floor {z : Site} {x : Plane} (hx : x ∈ cell z) (i : Fin 2) :
    ⌊x i⌋ = z i := by
  have h := hx i
  rw [Int.floor_eq_iff]
  exact h

private lemma disjoint_cells : Pairwise (fun z w : Site => Disjoint (cell z) (cell w)) := by
  intro z w hzw
  refine Set.disjoint_left.2 (fun x hx hy => hzw ?_)
  funext i
  exact (cell_floor hx i).symm.trans (cell_floor hy i)

private lemma mem_floor_cell (x : Plane) : x ∈ cell (fun i => ⌊x i⌋) :=
  fun _ => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

private lemma plane_norm_sq (x : Plane) : ‖x‖ ^ 2 = ∑ i : Fin 2, (x i) ^ 2 := by
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  simp

private lemma sq_cellRadius : cellRadius ^ 2 = 1 / 2 :=
  Real.sq_sqrt (by norm_num)

private lemma cellRadius_nonneg : 0 ≤ cellRadius := Real.sqrt_nonneg _

lemma cell_dist_le {z : Site} {x : Plane} (hx : x ∈ cell z) :
    ‖x - siteCenter z‖ ≤ cellRadius := by
  have h (i : Fin 2) : ((x - siteCenter z) i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    change (x i - ((z i : ℝ) + 1 / 2)) ^ 2 ≤ _
    obtain ⟨hl, hu⟩ := hx i
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le)]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
  rw [← plane_norm_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs
  norm_num [nsmul_eq_mul] at hs
  exact le_of_pow_le_pow_left₀ (by omega) cellRadius_nonneg (hs.trans_eq sq_cellRadius.symm)

lemma nearest_site_bound (z : Site) : cellRadius ≤ ‖siteCenter z‖ := by
  have h (i : Fin 2) : (1 / 2 : ℝ) ^ 2 ≤ (siteCenter z i) ^ 2 := by
    change _ ≤ ((z i : ℝ) + 1 / 2) ^ 2
    have hi : 0 ≤ z i ∨ z i ≤ -1 := by omega
    rcases hi with h | h
    · nlinarith [show (0 : ℝ) ≤ (z i : ℝ) by exact_mod_cast h]
    · have hz : (z i : ℝ) ≤ -1 := by exact_mod_cast h
      nlinarith [mul_nonneg (show 0 ≤ -(z i : ℝ) by linarith)
        (show 0 ≤ -(z i : ℝ) - 1 by linarith)]
  have hs : (∑ _i : Fin 2, (1 / 2 : ℝ) ^ 2) ≤ ∑ i, (siteCenter z i) ^ 2 :=
    Finset.sum_le_sum (fun i _ => h i)
  rw [← plane_norm_sq (siteCenter z), Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs
  norm_num [nsmul_eq_mul] at hs
  exact le_of_pow_le_pow_left₀ (by omega) (norm_nonneg _) (sq_cellRadius.trans_le hs)

def sitesIn (r : ℝ) : Set Site := {z | ‖siteCenter z‖ ≤ r}

lemma sitesIn_finite (r : ℝ) : (sitesIn r).Finite := by
  apply (Set.Finite.pi (t := fun _ : Fin 2 => Icc (⌈-r - 1⌉ : ℤ) ⌊r⌋)
    (fun _ => Set.finite_Icc _ _)).subset
  intro z hz
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
  have hr (i : Fin 2) : |siteCenter z i| ≤ r :=
    (show |siteCenter z i| ≤ ‖siteCenter z‖ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (siteCenter z) i).trans hz
  intro i
  have h := abs_le.mp (hr i)
  change -r ≤ (z i : ℝ) + 1 / 2 ∧ (z i : ℝ) + 1 / 2 ≤ r at h
  exact ⟨Int.ceil_le.2 (by linarith [h.1]), Int.le_floor.2 (by linarith [h.2])⟩

noncomputable def ballCount (r : ℝ) : ℝ := (sitesIn_finite r).toFinset.card

private def cellsIn (r : ℝ) : Set Plane := ⋃ z ∈ sitesIn r, cell z

private lemma cellsIn_volume (r : ℝ) : volume (cellsIn r) = ENNReal.ofReal (ballCount r) := by
  unfold cellsIn
  rw [show (⋃ z ∈ sitesIn r, cell z) = ⋃ z ∈ (sitesIn_finite r).toFinset, cell z by simp]
  rw [measure_biUnion_finset (fun z _ w _ h => disjoint_cells h) (fun z _ => cell_measurable z)]
  simp [cell_volume, ballCount]

lemma ballCount_bounds {r : ℝ} (hr : 0 ≤ r) :
    Real.pi * (max 0 (r - cellRadius)) ^ 2 ≤ ballCount r ∧
      ballCount r ≤ Real.pi * (r + cellRadius) ^ 2 := by
  have hu : cellsIn r ⊆ Metric.closedBall (0 : Plane) (r + cellRadius) := by
    intro x hx
    simp only [cellsIn, mem_iUnion] at hx
    obtain ⟨z, hz, hx⟩ := hx
    change ‖siteCenter z‖ ≤ r at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖x‖ = ‖(x - siteCenter z) + siteCenter z‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - siteCenter z‖ + ‖siteCenter z‖ := norm_add_le _ _
      _ ≤ r + cellRadius := by linarith [cell_dist_le hx]
  have hupper := measure_mono (μ := volume) hu
  rw [cellsIn_volume, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by linarith [cellRadius_nonneg] : 0 ≤ r + cellRadius), ← ENNReal.ofReal_mul (by positivity : 0 ≤ (r + cellRadius) ^ 2), mul_comm _ Real.pi]
    at hupper
  refine ⟨?_, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hupper⟩
  by_cases hd : cellRadius ≤ r
  · rw [max_eq_right (sub_nonneg.mpr hd)]
    have hl : Metric.closedBall (0 : Plane) (r - cellRadius) ⊆ cellsIn r := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      simp only [cellsIn, mem_iUnion]
      refine ⟨fun i => ⌊x i⌋, ?_, mem_floor_cell x⟩
      change ‖siteCenter (fun i => ⌊x i⌋)‖ ≤ r
      calc
        _ = ‖x + -(x - siteCenter (fun i => ⌊x i⌋))‖ := by rw [← sub_eq_add_neg, sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - siteCenter (fun i => ⌊x i⌋)‖ := by
          simpa only [norm_neg] using norm_add_le x (-(x - siteCenter (fun i => ⌊x i⌋)))
        _ ≤ r := by linarith [cell_dist_le (mem_floor_cell x)]
    have hlower := measure_mono (μ := volume) hl
    rw [cellsIn_volume, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (sub_nonneg.mpr hd), ← ENNReal.ofReal_mul (by positivity : 0 ≤ (r - cellRadius) ^ 2), mul_comm _ Real.pi] at hlower
    exact (ENNReal.ofReal_le_ofReal_iff (by unfold ballCount; positivity)).1 hlower
  · rw [max_eq_left (by linarith), zero_pow (by decide), mul_zero]
    unfold ballCount
    positivity

lemma ballCount_eq_zero {r : ℝ} (hr : r < cellRadius) : ballCount r = 0 := by
  unfold ballCount
  rw [Finset.card_eq_zero.mpr]
  · norm_num
  · apply Finset.eq_empty_iff_forall_not_mem.2
    intro z hz
    have h : ‖siteCenter z‖ ≤ r := (Set.Finite.mem_toFinset (sitesIn_finite r)).1 hz
    exact (not_lt_of_ge ((nearest_site_bound z).trans h)) hr

noncomputable def geometryFactor (r : ℝ) : ℝ := ballCount r / (Real.pi * r ^ 2)

theorem geometryFactor_bounds (r : ℝ) :
    (0 ≤ geometryFactor r ∧ geometryFactor r ≤ 4) ∧
      (r < cellRadius → geometryFactor r = 0) := by
  have hzero (h : r < cellRadius) : geometryFactor r = 0 := by
    simp [geometryFactor, ballCount_eq_zero h]
  refine ⟨?_, hzero⟩
  by_cases hd : r < cellRadius
  · rw [hzero hd]
    norm_num
  have hc : 0 < cellRadius := Real.sqrt_pos.2 (by norm_num)
  have hr : cellRadius ≤ r := le_of_not_gt hd
  refine ⟨by unfold geometryFactor ballCount; positivity, ?_⟩
  have hp := hc.trans_le hr
  apply (div_le_iff₀ (by positivity : 0 < Real.pi * r ^ 2)).2
  calc
    ballCount r ≤ Real.pi * (r + cellRadius) ^ 2 :=
      (ballCount_bounds (hc.le.trans hr)).2
    _ ≤ 4 * (Real.pi * r ^ 2) := by
      nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ (2 * r) ^ 2 - (r + cellRadius) ^ 2 by
        nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 3 * r + cellRadius by linarith)])]

theorem geometryFactor_limit : Tendsto geometryFactor atTop (𝓝 1) := by
  have hdiv : Tendsto (fun r : ℝ => cellRadius / r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0)).const_mul cellRadius
  have hl : Tendsto (fun r : ℝ => (1 - cellRadius / r) ^ 2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).pow 2
  have hu : Tendsto (fun r : ℝ => (1 + cellRadius / r) ^ 2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop cellRadius] with r hr
    have hp : 0 < r := cellRadius_nonneg.trans_lt hr
    have h := (ballCount_bounds hp.le).1
    rw [max_eq_right (sub_nonneg.mpr hr.le)] at h
    apply (le_div_iff₀ (by positivity : 0 < Real.pi * r ^ 2)).2
    convert h using 1
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop cellRadius] with r hr
    have hp : 0 < r := cellRadius_nonneg.trans_lt hr
    have h := (ballCount_bounds hp.le).2
    apply (div_le_iff₀ (by positivity : 0 < Real.pi * r ^ 2)).2
    convert h using 1
    field_simp
    ring

#print axioms ballCount_bounds
#print axioms geometryFactor_bounds
#print axioms geometryFactor_limit



/-! ## Detection sums and the lattice integral -/

noncomputable def detection (r : ℝ) (z : Site) : ℝ≥0∞ :=
  (Ici ‖siteCenter z‖).indicator (fun _ => 1) r

lemma measurable_detection (z : Site) : Measurable (fun r => detection r z) :=
  measurable_const.indicator measurableSet_Ici

theorem ballCount_eq_tsum (r : ℝ) :
    ENNReal.ofReal (ballCount r) = ∑' z, detection r z := by
  rw [tsum_eq_sum (s := (sitesIn_finite r).toFinset)]
  · have h (z : Site) (hz : z ∈ (sitesIn_finite r).toFinset) : detection r z = 1 := by
      have hz' : ‖siteCenter z‖ ≤ r := (Set.Finite.mem_toFinset (sitesIn_finite r)).1 hz
      simp [detection, hz']
    rw [Finset.sum_congr rfl h]
    simp [ballCount]
  · intro z hz
    have hz' : ¬ ‖siteCenter z‖ ≤ r := fun h => hz ((Set.Finite.mem_toFinset (sitesIn_finite r)).2 h)
    simp [detection, hz']

lemma measurable_ballCount : Measurable ballCount := by
  have h : ballCount = fun r => (∑' z, detection r z).toReal := by
    funext r
    rw [← ballCount_eq_tsum, ENNReal.toReal_ofReal (by unfold ballCount; positivity)]
  rw [h]
  exact (Measurable.ennreal_tsum measurable_detection).ennreal_toReal

lemma measurable_geometryFactor : Measurable geometryFactor :=
  measurable_ballCount.div (measurable_const.mul (measurable_id.pow_const 2))

/-- Integrating the lattice count includes every transmitter. The window
event at site z is the radius event `‖siteCenter z‖ ≤ R ω`. -/
theorem lattice_detection_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {R : Ω → ℝ} (hR : Measurable R) :
    (∑' z : Site, μ {ω | ‖siteCenter z‖ ≤ R ω}) =
      ∫⁻ ω, ENNReal.ofReal (ballCount (R ω)) ∂μ := by
  simp_rw [ballCount_eq_tsum]
  rw [lintegral_tsum (f := fun z ω => detection (R ω) z)
    (fun z => ((measurable_detection z).comp hR).aemeasurable)]
  apply tsum_congr
  intro z
  let s : Set Ω := {ω | ‖siteCenter z‖ ≤ R ω}
  have hs : MeasurableSet s := measurableSet_le measurable_const hR
  have heq : (fun ω => detection (R ω) z) = s.indicator (fun _ => 1) := by
    funext ω
    by_cases h : ‖siteCenter z‖ ≤ R ω <;> simp [detection, s, h]
  rw [heq, lintegral_indicator_const hs, one_mul]

/-- The square of a site probability uses a single common radius equal
to the minimum of two independent draws. -/
theorem lattice_squared_detection_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {R : Ω → ℝ} (hR : Measurable R) :
    (∑' z : Site, (μ {ω | ‖siteCenter z‖ ≤ R ω}) ^ 2) =
      ∫⁻ ω : Ω × Ω, ENNReal.ofReal (ballCount (min (R ω.1) (R ω.2))) ∂(μ.prod μ) := by
  let S : Ω × Ω → ℝ := fun ω => min (R ω.1) (R ω.2)
  have hS : Measurable S := (hR.comp measurable_fst).min (hR.comp measurable_snd)
  change _ = ∫⁻ ω, ENNReal.ofReal (ballCount (S ω)) ∂(μ.prod μ)
  rw [← lattice_detection_sum _ hS]
  apply tsum_congr
  intro z
  rw [pow_two, ← Measure.prod_prod]
  congr 1
  ext x
  simp [S, le_min_iff]

/-- A finite second moment dominates the entire lattice sum. -/
theorem lattice_detection_sum_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {R : Ω → ℝ} (hR : Measurable R) :
    (∑' z : Site, μ {ω | ‖siteCenter z‖ ≤ R ω}) ≤
      ∫⁻ ω, ENNReal.ofReal (4 * Real.pi * (R ω) ^ 2) ∂μ := by
  rw [lattice_detection_sum μ hR]
  apply lintegral_mono
  intro ω
  apply ENNReal.ofReal_le_ofReal
  by_cases hd : R ω < cellRadius
  · rw [ballCount_eq_zero hd]
    positivity
  · have hp : 0 < R ω := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 / 2)).trans_le
      (le_of_not_gt hd)
    have hu := (geometryFactor_bounds (R ω)).1.2
    unfold geometryFactor at hu
    have h := (div_le_iff₀ (by positivity : 0 < Real.pi * R ω ^ 2)).1 hu
    nlinarith


/-! ## Geometry under diverging log radii -/

/-- A positive limiting scaled log radius makes the lattice factor tend to one. -/
lemma geometryFactor_exp_pos {β g : ℝ} (hβ : 0 < β) (hg : 0 < g)
    {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun s => geometryFactor (Real.exp (s * f s / β))) atTop (𝓝 1) := by
  apply geometryFactor_limit.comp (Real.tendsto_exp_atTop.comp ?_)
  apply tendsto_atTop.2
  intro b
  filter_upwards [(hf.eventually_const_lt (show g / 2 < g by linarith)),
    eventually_ge_atTop (max 0 (b * β / (g / 2)))] with s hs hs'
  apply (le_div_iff₀ hβ).2
  have hlow := (div_le_iff₀ (show 0 < g / 2 by positivity)).1 ((le_max_right _ _).trans hs')
  exact (by simpa only [mul_comm (g / 2)] using hlow : b * β ≤ s * (g / 2)).trans
    (mul_le_mul_of_nonneg_left hs.le ((le_max_left _ _).trans hs'))

/-- A negative limiting scaled log radius makes the lattice factor
eventually identically zero. -/
lemma geometryFactor_exp_neg {β g : ℝ} (hβ : 0 < β) (hg : g < 0)
    {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun s => geometryFactor (Real.exp (s * f s / β))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun s : ℝ => (g / 2 / β) * s) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (by linarith) hβ)
  have hrad : Tendsto (fun s => Real.exp (s * f s / β)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun _ => (Real.exp_pos _).le)) ?_
      (Real.tendsto_exp_atBot.comp hlin)
    filter_upwards [(hf.eventually_lt_const (show g < g / 2 by linarith)),
      eventually_ge_atTop (0 : ℝ)] with s hs hs0
    apply Real.exp_le_exp.2
    calc
      s * f s / β ≤ s * (g / 2) / β :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs.le hs0) hβ.le
      _ = g / 2 / β * s := by ring
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hrad.eventually_lt_const (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 / 2))]
    with s hs
  exact ((geometryFactor_bounds _).2 hs).symm

/-- The geometry limit for a finite reference measure and a converging
bounded weight. For the Gaussian pair tilt the sign of the limiting
normal variable decides whether a radius escapes or shrinks. -/
theorem tilted_geometry_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {β : ℝ} (hβ : 0 < β)
    {f w : ℝ → Ω → ℝ} {g : Ω → ℝ} (hg : Measurable g)
    (hf : ∀ s, Measurable (f s)) (hw : ∀ s, Measurable (w s))
    (hwBound : ∀ᶠ s in atTop, ∀ᵐ ω ∂μ, 0 ≤ w s ω ∧ w s ω ≤ 1)
    (hlim : ∀ᵐ ω ∂μ, g ω ≠ 0 ∧ Tendsto (fun s => f s ω) atTop (𝓝 (g ω)) ∧
      Tendsto (fun s => w s ω) atTop (𝓝 1)) :
    Tendsto (fun s => ∫ ω, w s ω * geometryFactor (Real.exp (s * f s ω / β)) ∂μ)
      atTop (𝓝 (μ.real {ω | 0 < g ω})) := by
  let A : Set Ω := {ω | 0 < g ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hg
  rw [← integral_indicator_one hA]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 4)
  · exact Eventually.of_forall fun s => ((hw s).mul (measurable_geometryFactor.comp
      (((hf s).const_mul s).div_const β).exp)).aestronglyMeasurable
  · filter_upwards [hwBound] with s hs
    filter_upwards [hs] with ω hω
    have h := (geometryFactor_bounds (Real.exp (s * f s ω / β))).1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hω.1 h.1)]
    exact (mul_le_mul_of_nonneg_left h.2 hω.1).trans (by linarith [hω.2])
  · exact integrable_const 4
  · filter_upwards [hlim] with ω hω
    rcases lt_or_gt_of_ne hω.1 with hn | hp
    · have hnot : ω ∉ A := by exact not_lt_of_ge hn.le
      simpa [Set.indicator_of_not_mem hnot] using
        hω.2.2.mul (geometryFactor_exp_neg hβ hn hω.2.1)
    · have hmem : ω ∈ A := hp
      simpa [Set.indicator_of_mem hmem] using
        hω.2.2.mul (geometryFactor_exp_pos hβ hp hω.2.1)

#print axioms lattice_detection_sum
#print axioms lattice_squared_detection_sum
#print axioms lattice_detection_sum_le
#print axioms tilted_geometry_limit


noncomputable def normalTail (a : ℝ) : ℝ :=
  ∫ t in Ioi a, ProbabilityTheory.gaussianPDFReal 0 1 t

private lemma shifted_Ioi_integral (f : ℝ → ℝ) (a : ℝ) :
    (∫ x in Ioi (0 : ℝ), f (x + a)) = ∫ x in Ioi a, f x := by
  have he : (fun x : ℝ => x + a) = MeasurableEquiv.addRight a := rfl
  have hpre : (fun x : ℝ => x + a) ⁻¹' Ioi a = Ioi 0 := by
    ext x
    simp
  have h := (measurePreserving_add_right (volume : Measure ℝ) a).restrict_preimage
    (measurableSet_Ioi : MeasurableSet (Ioi a))
  rw [hpre, he] at h
  exact h.integral_comp (MeasurableEquiv.addRight a).measurableEmbedding f

private noncomputable def millsIntegrand (a u : ℝ) : ℝ :=
  Real.exp (-u - (u / a) ^ 2 / 2)

private lemma normalTail_scaled {a : ℝ} (ha : 0 < a) :
    normalTail a = Real.exp (-a ^ 2 / 2) / (Real.sqrt (2 * Real.pi) * a) *
      ∫ u in Ioi (0 : ℝ), millsIntegrand a u := by
  let f := ProbabilityTheory.gaussianPDFReal 0 1
  rw [normalTail, ← shifted_Ioi_integral f a]
  have h := integral_comp_mul_left_Ioi (fun t => f (t + a)) 0 (inv_pos.2 ha)
  simp only [mul_zero, inv_inv, smul_eq_mul] at h
  have heq : (fun x : ℝ => f (a⁻¹ * x + a)) =
      fun u => (Real.exp (-a ^ 2 / 2) / Real.sqrt (2 * Real.pi)) * millsIntegrand a u := by
    funext u
    simp only [f, ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
      inv_one, one_mul, millsIntegrand]
    rw [show -(a⁻¹ * u + a) ^ 2 / 2 = -a ^ 2 / 2 + (-u - (u / a) ^ 2 / 2) by
      field_simp; ring, Real.exp_add]
    ring
  rw [heq, integral_const_mul] at h
  calc
    _ = (a * (∫ x in Ioi (0 : ℝ), f (x + a))) / a := by field_simp
    _ = _ := by rw [← h]; ring

/-- The full leading constant of the Gaussian upper tail. -/
theorem normalTail_mills_limit :
    Tendsto (fun a => normalTail a /
      (Real.exp (-a ^ 2 / 2) / (Real.sqrt (2 * Real.pi) * a))) atTop (𝓝 1) := by
  have hint : Tendsto (fun a => ∫ u in Ioi (0 : ℝ), millsIntegrand a u) atTop (𝓝 1) := by
    rw [← integral_exp_neg_Ioi_zero]
    apply tendsto_integral_filter_of_dominated_convergence (fun u => Real.exp (-u))
    · exact Eventually.of_forall fun a =>
        (show Continuous (millsIntegrand a) by unfold millsIntegrand; fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun a => ae_of_all _ fun u => by
        unfold millsIntegrand
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.2
        dsimp [millsIntegrand]
        nlinarith [sq_nonneg (u / a)]
    · exact integrableOn_exp_neg_Ioi _
    · exact ae_of_all _ fun u => by
        have hz : Tendsto (fun a : ℝ => u / a) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero :
            Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0)).const_mul u
        have h := Real.continuous_exp.continuousAt.tendsto.comp (((tendsto_const_nhds (x := -u)).sub ((hz.pow 2).div_const (2 : ℝ))))
        simpa [millsIntegrand, Function.comp_def] using h
  refine hint.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have hh : 0 < Real.exp (-a ^ 2 / 2) / (Real.sqrt (2 * Real.pi) * a) := by positivity
  rw [normalTail_scaled ha, mul_div_cancel_left₀ _ hh.ne']

/-- The exponential moment underlying the Weibull pair normalisation. -/
theorem exponential_power_moment {n k : ℝ} (hn : -1 < n) (hk : 0 < k) :
    (∫ t in Ioi (0 : ℝ), t ^ n * (k * Real.exp (-k * t))) =
      k ^ (-n) * Real.Gamma (1 + n) := by
  have h := integral_comp_mul_left_Ioi (fun t : ℝ => t ^ n * Real.exp (-t)) 0 hk
  simp only [mul_zero, smul_eq_mul] at h
  have heq : (∫ x in Ioi (0 : ℝ), (k * x) ^ n * Real.exp (-(k * x))) =
      k ^ n * ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-k * x) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [Real.mul_rpow hk.le (le_of_lt hx), neg_mul]
    ring
  have hg : Real.Gamma (1 + n) = ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-x) := by
    rw [Real.Gamma_eq_integral (by linarith : 0 < 1 + n)]
    simp only [show 1 + n - 1 = n by ring, mul_comm (Real.exp _) ]
  rw [heq, ← hg] at h
  have hpow : 0 < k ^ n := Real.rpow_pos_of_pos hk _
  rw [show (fun t : ℝ => t ^ n * (k * Real.exp (-k * t))) =
        (fun t : ℝ => k * (t ^ n * Real.exp (-k * t))) by funext t; ring,
    integral_const_mul, Real.rpow_neg hk.le]
  rw [← mul_div_cancel_left₀ (∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-k * x)) hpow.ne', h]
  field_simp
  ring

#print axioms normalTail_mills_limit
#print axioms exponential_power_moment




/-! ## Lognormal tilted integrals -/

noncomputable abbrev standardNormal := ProbabilityTheory.gaussianReal 0 1

theorem normal_density_tilt (a t : ℝ) :
    Real.exp (a * t - a ^ 2 / 2) * ProbabilityTheory.gaussianPDFReal 0 1 t =
      ProbabilityTheory.gaussianPDFReal 0 1 (t - a) := by
  simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
    inv_one, one_mul]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem normal_folded_half_tilt (a : ℝ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * ProbabilityTheory.gaussianPDFReal 0 1 t) =
      Real.exp (a ^ 2 / 2) * normalTail a := by
  have h := shifted_Ioi_integral (ProbabilityTheory.gaussianPDFReal 0 1) a
  rw [normalTail, ← h, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only
  have h := normal_density_tilt (-a) t
  rw [sub_neg_eq_add, neg_sq] at h
  rw [← h, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem standardNormal_pos_half : standardNormal.real (Ioi (0 : ℝ)) = 1 / 2 := by
  have hm : standardNormal.map (fun x : ℝ => -x) = standardNormal := by
    have h := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) (-1)
    have hc : (⟨(-1 : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) = 1 := by ext; norm_num
    simpa [standardNormal, hc] using h
  have hpre : (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 := by
    ext x
    simp
  have he := congrArg (fun (μ : Measure ℝ) => μ.real (Ioi 0)) hm
  simp only [Measure.real, Measure.map_apply measurable_neg measurableSet_Ioi, hpre] at he
  have hz : standardNormal ({0} : Set ℝ) = 0 :=
    ProbabilityTheory.gaussianReal_absolutelyContinuous 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
      (by simp)
  have hd : Disjoint (Iio (0 : ℝ)) ({0} : Set ℝ) := by simp [Set.disjoint_singleton_right]
  have hc : (Ioi (0 : ℝ))ᶜ = Iio 0 ∪ {0} := by
    ext x
    simp only [mem_compl_iff, mem_Ioi, not_lt, mem_union, mem_Iio, mem_singleton_iff]
    exact le_iff_lt_or_eq
  have ht := measureReal_add_measureReal_compl (μ := standardNormal) (s := Ioi (0 : ℝ))
    measurableSet_Ioi
  rw [hc, measureReal_union hd (measurableSet_singleton 0), measureReal_univ_eq_one] at ht
  have hzreal : standardNormal.real ({0} : Set ℝ) = 0 := by simp [Measure.real, hz]
  rw [hzreal, add_zero] at ht
  unfold Measure.real at ht ⊢
  linarith

/-- The fixed reference measure for the rescaled Gaussian pair integral.
The second coordinate is rate-one exponential. -/
noncomputable def normalPairReference : Measure (ℝ × ℝ) :=
  standardNormal.prod (ProbabilityTheory.expMeasure 1)

noncomputable def normalPairLogRadius (δ β s l : ℝ) (x : ℝ × ℝ) : ℝ :=
  (l + s * (x.1 - x.2 / (δ * s / Real.sqrt 2)) / Real.sqrt 2) / β

/-- The rescaled lognormal pair lattice integral tends to one-half.
The residual weight is the quadratic factor from the substitution
(J=u/a), with (a=deltasigma/sqrt{2}). -/
theorem lognormal_pair_geometry_limit {δ β l : ℝ} (hδ : 0 < δ) (hβ : 0 < β)
    {logScale : ℝ → ℝ} (hc : Tendsto logScale atTop (𝓝 l)) :
    Tendsto (fun s => ∫ x, Real.exp (-(x.2 / (δ * s / Real.sqrt 2)) ^ 2 / 2) *
        geometryFactor (Real.exp (normalPairLogRadius δ β s (logScale s) x))
      ∂normalPairReference) atTop (𝓝 (1 / 2)) := by
  letI := ProbabilityTheory.isProbabilityMeasureExponential (show (0 : ℝ) < 1 by norm_num)
  letI : IsProbabilityMeasure normalPairReference := by
    unfold normalPairReference
    infer_instance
  let f (s : ℝ) (x : ℝ × ℝ) :=
    logScale s / s + (x.1 - x.2 / (δ * s / Real.sqrt 2)) / Real.sqrt 2
  let w (s : ℝ) (x : ℝ × ℝ) := Real.exp (-(x.2 / (δ * s / Real.sqrt 2)) ^ 2 / 2)
  let g (x : ℝ × ℝ) := x.1 / Real.sqrt 2
  have hA : {x : ℝ × ℝ | 0 < g x} = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext x
    simp [g, div_pos_iff, Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
  have hlim : ∀ᵐ x ∂normalPairReference, g x ≠ 0 ∧
      Tendsto (fun s => f s x) atTop (𝓝 (g x)) ∧ Tendsto (fun s => w s x) atTop (𝓝 1) := by
    have hz : normalPairReference {x | ¬ g x ≠ 0} = 0 := by
      rw [show {x | ¬ g x ≠ 0} = ({0} : Set ℝ) ×ˢ (univ : Set ℝ) by
        ext x
        simp [g, Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]]
      unfold normalPairReference
      rw [Measure.prod_prod, measure_univ, mul_one]
      exact ProbabilityTheory.gaussianReal_absolutelyContinuous 0
        (by norm_num : (1 : ℝ≥0) ≠ 0) (by simp)
    filter_upwards [show ∀ᵐ x ∂normalPairReference, g x ≠ 0 from hz] with x hx
    have hi : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hsmall : Tendsto (fun s : ℝ => x.2 / (δ * s / Real.sqrt 2)) atTop (𝓝 0) := by
      have h := hi.const_mul (x.2 * Real.sqrt 2 / δ)
      simp only [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have hsq : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hδ.ne', hs.ne', hsq]
    have hlogs : Tendsto (fun s : ℝ => logScale s / s) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hc.mul hi
    have hsub := ((tendsto_const_nhds (x := x.1)).sub hsmall).div_const (Real.sqrt 2)
    have hwlim := Real.continuous_exp.continuousAt.tendsto.comp ((hsmall.pow 2).neg.div_const 2)
    exact ⟨hx, by simpa [f, g] using hlogs.add hsub,
      by simpa [w, Function.comp_def] using hwlim⟩
  have hwBound : ∀ᶠ s : ℝ in atTop, ∀ᵐ x ∂normalPairReference, 0 ≤ w s x ∧ w s x ≤ 1 :=
    Eventually.of_forall fun s => ae_of_all _ fun x =>
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))⟩
  have h := tilted_geometry_limit normalPairReference hβ
    (measurable_fst.div_const _) (fun s => by unfold f; fun_prop)
    (fun s => by unfold w; fun_prop) hwBound hlim
  rw [hA, normalPairReference, measureReal_prod_prod, measureReal_univ_eq_one, mul_one,
    standardNormal_pos_half] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  congr with x
  congr 3
  unfold f normalPairLogRadius
  field_simp [hs.ne']
  ring

#print axioms normal_density_tilt
#print axioms normal_folded_half_tilt
#print axioms standardNormal_pos_half
#print axioms lognormal_pair_geometry_limit

/-- The one-draw lognormal lattice factor after translating the
tilted Gaussian back to a standard normal. -/
theorem lognormal_single_geometry_limit {δ β l : ℝ} (hδ : 0 < δ) (hβ : 0 < β)
    {logScale : ℝ → ℝ} (hc : Tendsto logScale atTop (𝓝 l)) :
    Tendsto (fun s => ∫ z, geometryFactor
      (Real.exp ((logScale s + δ * s ^ 2 / 2 + s * z) / β)) ∂standardNormal)
      atTop (𝓝 1) := by
  have hone : (∫ _z : ℝ, (1 : ℝ) ∂standardNormal) = 1 := by simp
  rw [← hone]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 4)
  · exact Eventually.of_forall fun s =>
      (measurable_geometryFactor.comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun s => ae_of_all _ fun z => by
      have h := (geometryFactor_bounds (Real.exp ((logScale s + δ * s ^ 2 / 2 + s * z) / β))).1
      simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  · exact integrable_const 4
  · exact ae_of_all _ fun z => by
      apply geometryFactor_limit.comp (Real.tendsto_exp_atTop.comp ?_)
      apply tendsto_atTop.2
      intro B
      filter_upwards [hc.eventually_const_lt (show l - 1 < l by linarith),
        eventually_ge_atTop (max 1 (max (-4 * z / δ) (4 * (B * β - l + 1) / δ)))] with s hs hS
      have hs1 : 1 ≤ s := (le_max_left _ _).trans hS
      have hS' := (le_max_right _ _).trans hS
      have hZ := (div_le_iff₀ hδ).1 ((le_max_left _ _).trans hS')
      have hBs := (div_le_iff₀ hδ).1 ((le_max_right _ _).trans hS')
      apply (le_div_iff₀ hβ).2
      nlinarith [mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ s * δ + 4 * z by linarith),
        mul_nonneg (sub_nonneg.mpr hs1) (show 0 ≤ s * δ by positivity)]

#print axioms lognormal_single_geometry_limit
/-! ## Weibull tilted integrals -/

noncomputable def weibullTiltDensity (n k t : ℝ) : ℝ :=
  t ^ n * (k * Real.exp (-k * t)) / (k ^ (-n) * Real.Gamma (1 + n))

private lemma powerExp_integrable {n k : ℝ} (hn : -1 < n) (hk : 0 < k) :
    IntegrableOn (fun t : ℝ => t ^ n * (k * Real.exp (-k * t))) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (show 0 < 1 + n by linarith)
  simp only [show 1 + n - 1 = n by ring] at h
  have hs := (integrableOn_Ioi_comp_mul_left_iff
    (fun t : ℝ => Real.exp (-t) * t ^ n) 0 (a := k) hk).2 (by simpa using h)
  refine (hs.const_mul (k / k ^ n)).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  have hp : k ^ n ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
  rw [Real.mul_rpow hk.le ht.le, neg_mul]
  field_simp [hp]
  ring

private lemma weibullTiltDensity_nonneg {n k t : ℝ} (hn : -1 < n) (hk : 0 < k)
    (ht : 0 < t) : 0 ≤ weibullTiltDensity n k t := by
  unfold weibullTiltDensity
  have hGamma := Real.Gamma_pos_of_pos (show 0 < 1 + n by linarith)
  positivity

private lemma weibullTilt_moment {n k : ℝ} (hn : -1 < n) (hk : 0 < k)
    (j : ℕ) : (∫ t in Ioi (0 : ℝ), t ^ j * weibullTiltDensity n k t) =
      (k ^ (-(n + j)) * Real.Gamma (1 + (n + j))) /
        (k ^ (-n) * Real.Gamma (1 + n)) := by
  rw [← exponential_power_moment (show -1 < n + (j : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) j]) hk,
    ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  dsimp [weibullTiltDensity]
  rw [Real.rpow_add ht', Real.rpow_natCast]
  ring

private lemma weibullTilt_moment_integrable {n k : ℝ} (hn : -1 < n) (hk : 0 < k) (j : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ j * weibullTiltDensity n k t) (Ioi 0) := by
  refine ((powerExp_integrable (n := n + (j : ℝ))
    (show -1 < n + (j : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) j]) hk).div_const
      (k ^ (-n) * Real.Gamma (1 + n))).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  have ht' : 0 < t := ht
  dsimp [weibullTiltDensity]
  rw [Real.rpow_add ht', Real.rpow_natCast]
  ring

/-- The three moments used for concentration of the tilted Weibull
draw. The density is Gamma with shape (1+n) and rate (k). -/
theorem weibullTilt_moments {n k : ℝ} (hn : -1 < n) (hk : 0 < k) :
    (∫ t in Ioi (0 : ℝ), weibullTiltDensity n k t) = 1 ∧
    (∫ t in Ioi (0 : ℝ), t * weibullTiltDensity n k t) = (1 + n) / k ∧
    (∫ t in Ioi (0 : ℝ), t ^ 2 * weibullTiltDensity n k t) =
       (1 + n) * (2 + n) / k ^ 2 := by
  have h0 := weibullTilt_moment hn hk 0
  have h1 := weibullTilt_moment hn hk 1
  have h2 := weibullTilt_moment hn hk 2
  have hGamma : 0 < Real.Gamma (1 + n) := Real.Gamma_pos_of_pos (by linarith)
  have hkn : 0 < k ^ (-n) := Real.rpow_pos_of_pos hk _
  norm_num at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · simpa [hGamma.ne', hkn.ne'] using h0
  · rw [h1, show 1 + (n + 1) = (1 + n) + 1 by ring,
      Real.Gamma_add_one (show 1 + n ≠ 0 by linarith),
      show -1 + -n = -n + (-1) by ring, Real.rpow_add hk, Real.rpow_neg_one]
    field_simp [hGamma.ne', hkn.ne']
    ring
  · rw [h2, show 1 + (n + 2) = (2 + n) + 1 by ring,
      Real.Gamma_add_one (show 2 + n ≠ 0 by linarith),
      show 2 + n = (1 + n) + 1 by ring,
      Real.Gamma_add_one (show 1 + n ≠ 0 by linarith),
      show -2 + -n = -n + (-2) by ring, Real.rpow_add hk, Real.rpow_neg hk.le (2 : ℝ),
      Real.rpow_two]
    field_simp [hGamma.ne', hkn.ne']
    ring

theorem weibullTilt_variance {n k : ℝ} (hn : -1 < n) (hk : 0 < k) :
    (∫ t in Ioi (0 : ℝ), (t - (1 + n) / k) ^ 2 * weibullTiltDensity n k t) =
      (1 + n) / k ^ 2 := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let f := weibullTiltDensity n k
  let m := (1 + n) / k
  have i₀ : Integrable f μ := by simpa [μ, f] using weibullTilt_moment_integrable hn hk 0
  have i₁ : Integrable (fun t => t * f t) μ := by
    simpa [μ, f] using weibullTilt_moment_integrable hn hk 1
  have i₂ : Integrable (fun t => t ^ 2 * f t) μ := weibullTilt_moment_integrable hn hk 2
  have h (t : ℝ) : (t - m) ^ 2 * f t = (t ^ 2 * f t - (2 * m) * (t * f t)) + m ^ 2 * f t := by ring
  change (∫ t, (t - m) ^ 2 * f t ∂μ) = _
  simp_rw [h]
  have i₁' : Integrable (fun t => (2 * m) * (t * f t)) μ := i₁.const_mul _
  have i₀' : Integrable (fun t => m ^ 2 * f t) μ := i₀.const_mul _
  have i₂' : Integrable (fun t => t ^ 2 * f t - (2 * m) * (t * f t)) μ := i₂.sub i₁'
  rw [integral_add i₂' i₀', integral_sub i₂ i₁', integral_const_mul, integral_const_mul]
  obtain ⟨h₀, h₁, h₂⟩ := weibullTilt_moments hn hk
  rw [h₀, h₁, h₂]
  dsimp [m]
  field_simp
  ring

#print axioms weibullTilt_moments
#print axioms weibullTilt_variance



/-- Real-shape upper bound sufficient for escape of both Weibull tilts.
Separate one tenth of the exponential factor and maximise the rest
using `log x ≤ x - 1`. -/
theorem weibullGamma_log_bound {n : ℝ} (hn : 0 < n) :
    Real.log (Real.Gamma (1 + n)) ≤
      Real.log 10 + n * (Real.log (n / (9 / 10)) - 1) := by
  let a : ℝ := 9 / 10
  let M := n * (Real.log (n / a) - 1)
  have ha : 0 < a := by norm_num [a]
  have hmax (t : ℝ) (ht : 0 < t) : n * Real.log t - a * t ≤ M := by
    have hna := div_pos hn ha
    have h := Real.log_le_sub_one_of_pos (div_pos ht hna)
    rw [Real.log_div ht.ne' hna.ne'] at h
    have hm := mul_le_mul_of_nonneg_left h hn.le
    have he : n * (t / (n / a) - 1) = a * t - n := by
      field_simp [hn.ne', ha.ne']
      ring
    rw [he] at hm
    unfold M
    linarith
  have hInt := Real.GammaIntegral_convergent (show 0 < 1 + n by linarith)
  simp only [show 1 + n - 1 = n by ring] at hInt
  have hB := (integrableOn_exp_mul_Ioi (show -(1 / 10 : ℝ) < 0 by norm_num) 0).const_mul
    (Real.exp M)
  have hc : Real.Gamma (1 + n) ≤ Real.exp M * 10 := by
    rw [Real.Gamma_eq_integral (by linarith : 0 < 1 + n),
      show 1 + n - 1 = n by ring]
    have hle : (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ n) ≤
        ∫ t in Ioi (0 : ℝ), Real.exp M * Real.exp (-(1 / 10 : ℝ) * t) := by
      apply integral_mono_ae hInt hB
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
      have ht' : 0 < t := ht
      rw [Real.rpow_def_of_pos ht', ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have h := hmax t ht'
      dsimp [a] at h
      linarith
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 10 : ℝ) < 0)] at hle
    norm_num at hle
    exact hle
  have h := Real.log_le_log (Real.Gamma_pos_of_pos (show 0 < 1 + n by linarith)) hc
  rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h
  simpa [a, M, add_comm] using h

/-- Under either Weibull tilt, the weighted probability below
(9n/20) tends to zero. The bound comes directly from the variance. -/
theorem weibullTilt_low_tail {n k : ℝ} (hn : 0 < n) (hk : 0 < k) (hk₂ : k ≤ 2) :
    (∫ t in Ioc (0 : ℝ) (9 * n / 20), weibullTiltDensity n k t) ≤
      (1 + n) / k ^ 2 / (n / 20) ^ 2 := by
  let m := (1 + n) / k
  let D := weibullTiltDensity n k
  have hn' : -1 < n := by linarith
  have hI : IntegrableOn D (Ioi (0 : ℝ)) := by
    simpa [D] using weibullTilt_moment_integrable hn' hk 0
  have hV : IntegrableOn (fun t : ℝ => (t - m) ^ 2 * D t) (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => t * D t) (Ioi 0) := by
      simpa [D] using weibullTilt_moment_integrable hn' hk 1
    have h2 : IntegrableOn (fun t : ℝ => t ^ 2 * D t) (Ioi 0) :=
      weibullTilt_moment_integrable hn' hk 2
    refine ((h2.sub (h1.const_mul (2 * m))).add (hI.const_mul (m ^ 2))).congr ?_
    exact ae_of_all _ (fun t => by
      change t ^ 2 * D t - (2 * m) * (t * D t) + m ^ 2 * D t = (t - m) ^ 2 * D t
      ring)
  have hM : n / 2 ≤ m := by
    apply (le_div_iff₀ hk).2
    nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hk₂)]
  have hVn (t : ℝ) (ht : 0 < t) : 0 ≤ (t - m) ^ 2 * D t :=
    mul_nonneg (sq_nonneg _) (weibullTiltDensity_nonneg hn' hk ht)
  have hs : Ioc (0 : ℝ) (9 * n / 20) ⊆ Ioi 0 := fun _ h => h.1
  apply (le_div_iff₀ (show 0 < (n / 20) ^ 2 by positivity)).2
  rw [mul_comm, ← integral_const_mul]
  calc
    _ ≤ ∫ t in Ioc (0 : ℝ) (9 * n / 20), (t - m) ^ 2 * D t := by
      apply setIntegral_mono_on ((hI.mono_set hs).const_mul _) (hV.mono_set hs) measurableSet_Ioc
      intro t ht
      have hd : n / 20 ≤ m - t := by linarith [ht.2]
      have hsquare : (n / 20) ^ 2 ≤ (t - m) ^ 2 := by
        rw [← neg_sub, neg_sq]
        exact pow_le_pow_left₀ (by positivity) hd _
      exact mul_le_mul_of_nonneg_right hsquare (weibullTiltDensity_nonneg hn' hk ht.1)
    _ ≤ ∫ t in Ioi (0 : ℝ), (t - m) ^ 2 * D t := by
      apply setIntegral_mono_set hV _ hs.eventuallyLE
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
      exact hVn t ht
    _ = _ := weibullTilt_variance hn' hk

#print axioms weibullGamma_log_bound
#print axioms weibullTilt_low_tail




noncomputable def weibullTiltRadius (δ β n l t : ℝ) : ℝ :=
  Real.exp ((l + (n * Real.log t - Real.log (Real.Gamma (1 + n))) / δ) / β)

/-- Uniform escape above the concentration threshold, for a scale whose
logarithm has a finite limit. -/
theorem weibullTilt_radius_escape {δ β l : ℝ} (hδ : 0 < δ) (hβ : 0 < β)
    {logScale : ℝ → ℝ} (hc : Tendsto logScale atTop (𝓝 l)) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ t, 9 * n / 20 ≤ t →
      R ≤ weibullTiltRadius δ β n (logScale n) t := by
  let η := 1 + Real.log (81 / 200 : ℝ)
  have hη : 0 < η := by
    have he := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
    have hp : (1 : ℝ) < (81 / 200 : ℝ) * Real.exp 1 := by nlinarith
    have hlog := Real.log_lt_log (show 0 < (1 : ℝ) by norm_num) hp
    rwa [Real.log_one, Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp, add_comm] at hlog
  let B := (max (Real.log R) 0 * β - (l - 1)) * δ + Real.log 10
  filter_upwards [eventually_ge_atTop (max 1 (B / η)),
    hc.eventually_const_lt (show l - 1 < l by linarith)] with n hn hlog t ht
  have hn0 : 0 < n := zero_lt_one.trans_le ((le_max_left _ _).trans hn)
  have ht0 : 0 < t := (by positivity : 0 < 9 * n / 20).trans_le ht
  have htlog := Real.log_le_log (show 0 < 9 * n / 20 by positivity) ht
  have hγ := weibullGamma_log_bound hn0
  have hlogEq : Real.log (9 * n / 20) - (Real.log (n / (9 / 10 : ℝ)) - 1) = η := by
    have he : (9 * n / 20) / (n / (9 / 10 : ℝ)) = 81 / 200 := by field_simp; ring
    rw [sub_sub_eq_add_sub, add_sub_right_comm, ← Real.log_div (by positivity : 9 * n / 20 ≠ 0) (by positivity : n / (9 / 10 : ℝ) ≠ 0),
      he]
    ring
  have hbig : B ≤ n * η := (div_le_iff₀ hη).1 ((le_max_right _ _).trans hn)
  have hv : n * η - Real.log 10 ≤ n * Real.log t - Real.log (Real.Gamma (1 + n)) := by
    have hh := mul_le_mul_of_nonneg_left htlog hn0.le
    rw [← hlogEq, mul_sub]
    linarith
  have hf : max (Real.log R) 0 ≤
      (logScale n + (n * Real.log t - Real.log (Real.Gamma (1 + n))) / δ) / β := by
    apply (le_div_iff₀ hβ).2
    have h := (le_div_iff₀ hδ).2 (by
      dsimp [B] at hbig
      linarith : (max (Real.log R) 0 * β - (l - 1)) * δ ≤
        n * Real.log t - Real.log (Real.Gamma (1 + n)))
    linarith
  by_cases hR : 0 < R
  · exact (Real.exp_log hR) ▸ Real.exp_le_exp.2 ((le_max_left _ _).trans hf)
  · exact (le_of_not_gt hR).trans (Real.exp_pos _).le

#print axioms weibullTilt_radius_escape


/-- Under either of the Weibull tilted densities, the expected lattice
factor tends to one. Here the real shape parameter is (1+n). -/
theorem weibull_tilted_geometry_limit {δ β k l : ℝ} (hδ : 0 < δ) (hβ : 0 < β)
    (hk : 0 < k) (hk₂ : k ≤ 2) {logScale : ℝ → ℝ}
    (hc : Tendsto logScale atTop (𝓝 l)) :
    Tendsto (fun n => ∫ t in Ioi (0 : ℝ),
      geometryFactor (weibullTiltRadius δ β n (logScale n) t) * weibullTiltDensity n k t)
      atTop (𝓝 1) := by
  have htail : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∫ t in Ioc (0 : ℝ) (9 * n / 20), weibullTiltDensity n k t) < ε := by
    intro ε hε
    have hlim : Tendsto (fun n : ℝ => (800 / k ^ 2) * n⁻¹) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℝ => n⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      simpa using h.const_mul (800 / k ^ 2)
    filter_upwards [hlim.eventually_lt_const hε, eventually_ge_atTop (1 : ℝ)] with n hn h1
    have hn0 : 0 < n := zero_lt_one.trans_le h1
    refine (weibullTilt_low_tail hn0 hk hk₂).trans_lt (lt_of_le_of_lt ?_ hn)
    have he : (1 + n) / k ^ 2 / (n / 20) ^ 2 =
        (400 / k ^ 2) * ((1 + n) / n) * n⁻¹ := by
      field_simp
      ring
    rw [he, show 800 / k ^ 2 = 400 / k ^ 2 * 2 by ring]
    gcongr
    exact (div_le_iff₀ hn0).2 (by linarith)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨R, hR⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 geometryFactor_limit (ε / 2) (by positivity))
  filter_upwards [weibullTilt_radius_escape hδ hβ hc R,
    htail (ε / 8) (by positivity), eventually_gt_atTop (0 : ℝ)] with n hEsc htailn hn
  let D := weibullTiltDensity n k
  let H (t : ℝ) := geometryFactor (weibullTiltRadius δ β n (logScale n) t)
  let μ := volume.restrict (Ioi (0 : ℝ))
  let A := Ioc (0 : ℝ) (9 * n / 20)
  have hA : MeasurableSet A := measurableSet_Ioc
  have hn' : -1 < n := by linarith
  have hD : Integrable D μ := by
    simpa [μ, D] using weibullTilt_moment_integrable hn' hk 0
  have hH : Measurable H := by
    apply measurable_geometryFactor.comp
    unfold weibullTiltRadius
    fun_prop
  have hd0 : ∀ᵐ t ∂μ, 0 ≤ D t := (ae_restrict_mem measurableSet_Ioi).mono
    (fun _ ht => weibullTiltDensity_nonneg hn' hk ht)
  have hB (t : ℝ) := (geometryFactor_bounds (weibullTiltRadius δ β n (logScale n) t)).1
  have hprod : Integrable (fun t => H t * D t) μ := by
    refine (hD.const_mul 4).mono' (hH.aestronglyMeasurable.mul hD.1) ?_
    filter_upwards [hd0] with t hd
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hB t).1 hd)]
    exact mul_le_mul_of_nonneg_right (hB t).2 hd
  have hmass : (∫ t, D t ∂μ) = 1 := (weibullTilt_moments hn' hk).1
  have hbound :
      (∫ t, |H t * D t - D t| ∂μ) ≤
        ∫ t, (ε / 2) * D t + 4 * A.indicator D t ∂μ := by
    apply integral_mono_ae ((hprod.sub hD).abs)
      ((hD.const_mul _).add ((hD.indicator hA).const_mul _))
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
      with t ht
    have hd : 0 ≤ D t := weibullTiltDensity_nonneg hn' hk ht
    change |H t * D t - D t| ≤ ε / 2 * D t + 4 * A.indicator D t
    rw [← sub_one_mul, abs_mul, abs_of_nonneg hd]
    by_cases htA : t ∈ A
    · rw [Set.indicator_of_mem htA]
      have hu : |H t - 1| ≤ 4 := abs_le.2 ⟨by linarith [(hB t).1], by linarith [(hB t).2]⟩
      linarith [mul_le_mul_of_nonneg_right hu hd,
        mul_nonneg (show 0 ≤ ε / 2 by positivity) hd]
    · rw [Set.indicator_of_not_mem htA, mul_zero, add_zero]
      have htbig : 9 * n / 20 ≤ t := by
        exact le_of_lt (lt_of_not_ge (fun hle => htA ⟨ht, hle⟩))
      have hsmall := hR _ (hEsc t htbig)
      rw [Real.dist_eq] at hsmall
      exact mul_le_mul_of_nonneg_right hsmall.le hd
  have hIntA : (∫ t, A.indicator D t ∂μ) = ∫ t in A, D t := by
    rw [integral_indicator hA, Measure.restrict_restrict hA,
      inter_eq_left.mpr (fun _ h => h.1)]
  rw [integral_add (hD.const_mul _) ((hD.indicator hA).const_mul _),
    integral_const_mul, integral_const_mul, hmass, mul_one, hIntA] at hbound
  change dist (∫ t, H t * D t ∂μ) 1 < ε
  rw [← hmass, Real.dist_eq, ← integral_sub hprod hD, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  simp only [Real.norm_eq_abs]
  exact hbound.trans_lt (by linarith)

#print axioms weibull_tilted_geometry_limit

/-! ## Independent observations and their intensity -/

section Processes

variable {ι α : Type*} [MeasurableSpace α]
variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

theorem infinitePi_eval {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) : (Measure.infinitePi μ).map (fun x => x i) = μ i := by
  classical
  ext A hA
  rw [Measure.map_apply (measurable_pi_apply i) hA]
  let t (j : ι) : Set (X j) := if h : j = i then h ▸ A else univ
  have he : (fun x : ∀ j, X j => x i) ⁻¹' A = Set.pi ({i} : Set ι) t := by
    ext x
    simp [t]
  rw [he, ← Finset.coe_singleton, Measure.infinitePi_pi]
  · simp [t]
  · simpa [t]

variable [Countable ι]

/-- Superpose counting measures on the window. The value on the event of an
infinite total count is set to the empty measure. -/
noncomputable def superpose (N : ∀ i, X i → Measure α) (x : ∀ i, X i) : Measure α :=
  let M := Measure.sum (fun i => N i (x i))
  if M univ < ⊤ then M else 0

theorem measurable_superpose (N : ∀ i, X i → Measure α) (hN : ∀ i, Measurable (N i)) :
    Measurable (superpose N) := by
  have mev (A : Set α) (hA : MeasurableSet A) :
      Measurable (fun x : ∀ i, X i => (Measure.sum fun i => N i (x i)) A) := by
    simp only [Measure.sum_apply _ hA]
    exact Measurable.ennreal_tsum fun i =>
      ((Measure.measurable_coe hA).comp (hN i)).comp (measurable_pi_apply i)
  exact (Measure.measurable_of_measurable_coe _ mev).ite
    (measurableSet_lt (mev univ .univ) measurable_const) measurable_const

/-- The independent superposition has finite mass almost surely when the
sum of the component expected masses is finite. -/
theorem superpose_ae_eq_sum {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (N : ∀ i, X i → Measure α) (hN : ∀ i, Measurable (N i))
    (hfin : (∑' i, ∫⁻ x, N i x univ ∂μ i) < ⊤) :
    (superpose N) =ᵐ[Measure.infinitePi μ] (fun x => Measure.sum fun i => N i (x i)) := by
  have hmeas (i : ι) : Measurable (fun x => N i x univ) :=
    (Measure.measurable_coe .univ).comp (hN i)
  have hm : Measurable (fun x : ∀ i, X i => (Measure.sum fun i => N i (x i)) univ) := by
    simp only [Measure.sum_apply _ MeasurableSet.univ]
    exact Measurable.ennreal_tsum fun i => (hmeas i).comp (measurable_pi_apply i)
  have h : (∫⁻ x, (Measure.sum fun i => N i (x i)) univ ∂(Measure.infinitePi μ)) < ⊤ := by
    simp only [Measure.sum_apply _ MeasurableSet.univ]
    rw [lintegral_tsum (f := fun i (x : ∀ j, X j) => N i (x i) univ)
      (fun i => ((hmeas i).comp (measurable_pi_apply i)).aemeasurable)]
    have he (i : ι) : (∫⁻ x : ∀ j, X j, N i (x i) univ ∂(Measure.infinitePi μ)) =
        ∫⁻ x, N i x univ ∂μ i := by
      rw [← lintegral_map (hmeas i) (measurable_pi_apply i), infinitePi_eval]
    simpa only [he] using hfin
  filter_upwards [ae_lt_top' hm.aemeasurable h.ne] with x hx
  exact if_pos hx

/-- Exact intensity on every measurable subset of the window. -/
theorem superpose_intensity {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (N : ∀ i, X i → Measure α) (hN : ∀ i, Measurable (N i))
    (hfin : (∑' i, ∫⁻ x, N i x univ ∂μ i) < ⊤)
    {A : Set α} (hA : MeasurableSet A) :
    (∫⁻ x, superpose N x A ∂(Measure.infinitePi μ)) =
      ∑' i, ∫⁻ x, N i x A ∂μ i := by
  have hmeas (i : ι) : Measurable (fun x => N i x A) :=
    (Measure.measurable_coe hA).comp (hN i)
  calc
    _ = ∫⁻ x, ∑' i, N i (x i) A ∂(Measure.infinitePi μ) := by
      apply lintegral_congr_ae
      filter_upwards [superpose_ae_eq_sum N hN hfin (μ := μ)] with x hx
      rw [hx, Measure.sum_apply _ hA]
    _ = _ := by
      rw [lintegral_tsum (f := fun i (x : ∀ j, X j) => N i (x i) A)
        (fun i => ((hmeas i).comp (measurable_pi_apply i)).aemeasurable)]
      apply tsum_congr
      intro i
      rw [← lintegral_map (hmeas _) (measurable_pi_apply _), infinitePi_eval]

end Processes

#print axioms superpose_ae_eq_sum
#print axioms superpose_intensity




/-! ## Wireless observation process -/

def observationWindow : Set ℝ := Ioc 0 1

noncomputable def inversePower (β c : ℝ) (z : Site) (u : ℝ) : ℝ :=
  ‖siteCenter z‖ ^ β / (c * u)

noncomputable def detectionRadius (β c u : ℝ) : ℝ :=
  (c * u) ^ (1 / β)

noncomputable def lognormalGain (β σ z : ℝ) : ℝ :=
  Real.exp (σ * z - (2 / β) * σ ^ 2 / 2)

noncomputable def weibullGain (β σ t : ℝ) : ℝ :=
  let b := Real.sqrt 6 * σ / Real.pi
  t ^ b / (Real.Gamma (1 + (2 / β) * b)) ^ (1 / (2 / β))

lemma inversePower_mem_window {β c u : ℝ} (hβ : 0 < β) (hc : 0 < c) (hu : 0 < u)
    (z : Site) : inversePower β c z u ∈ observationWindow ↔
      ‖siteCenter z‖ ≤ detectionRadius β c u := by
  have h : 0 < ‖siteCenter z‖ := (Real.sqrt_pos.2
    (by norm_num : (0 : ℝ) < 1 / 2)).trans_le (nearest_site_bound z)
  simp only [observationWindow, Set.mem_Ioc, inversePower, detectionRadius]
  rw [and_iff_right (by positivity : 0 < ‖siteCenter z‖ ^ β / (c * u)),
    div_le_iff₀ (mul_pos hc hu), one_mul]
  have hu' : 0 ≤ c * u := mul_nonneg hc.le hu.le
  rw [← Real.rpow_le_rpow_iff h.le (Real.rpow_nonneg hu' _) hβ,
    ← Real.rpow_mul hu', one_div_mul_cancel hβ.ne', Real.rpow_one]

noncomputable def observedPoint (β c : ℝ) (z : Site) (u : ℝ) : Measure ℝ := by
  classical
  exact Set.piecewise (inversePower β c z ⁻¹' observationWindow)
    (fun v => Measure.dirac (inversePower β c z v)) (fun _ => 0) u

private lemma measurable_inversePower (β c : ℝ) (z : Site) :
    Measurable (inversePower β c z) := by
  unfold inversePower
  fun_prop

lemma measurable_observedPoint (β c : ℝ) (z : Site) : Measurable (observedPoint β c z) := by
  classical
  have hW : MeasurableSet observationWindow := measurableSet_Ioc
  exact (Measure.measurable_dirac.comp (measurable_inversePower β c z)).piecewise
    (hW.preimage (measurable_inversePower β c z)) measurable_const

/-- Under an independent product of gain laws this is the observation
process on ((0,1]), realised by a counting measure on the ambient line. -/
noncomputable def fadingProcess (β c : ℝ) (u : Site → ℝ) : Measure ℝ :=
  superpose (observedPoint β c) u

private lemma observedPoint_intensity {β c : ℝ} (μ : Measure ℝ) (z : Site)
    {A : Set ℝ} (hA : MeasurableSet A) (hAW : A ⊆ observationWindow) :
    (∫⁻ u, observedPoint β c z u A ∂μ) = μ (inversePower β c z ⁻¹' A) := by
  have h : (fun u => observedPoint β c z u A) =
      (inversePower β c z ⁻¹' A).indicator (fun _ => 1) := by
    funext u
    by_cases hu : inversePower β c z u ∈ A
    · have hw := hAW hu
      simp [observedPoint, Set.piecewise, hw, Measure.dirac_apply' _ hA, hu]
    · by_cases hw : inversePower β c z u ∈ observationWindow
      all_goals simp [observedPoint, Set.piecewise, hw, Measure.dirac_apply' _ hA, hu]
  rw [h, lintegral_indicator_const (hA.preimage (measurable_inversePower β c z)), one_mul]

private lemma observedPoint_univ (β c : ℝ) (μ : Measure ℝ) (z : Site) :
    (∫⁻ u, observedPoint β c z u univ ∂μ) = μ (inversePower β c z ⁻¹' observationWindow) := by
  have hW : MeasurableSet observationWindow := measurableSet_Ioc
  rw [← observedPoint_intensity (β := β) (c := c) μ z hW Subset.rfl]
  apply lintegral_congr
  intro u
  by_cases hw : inversePower β c z u ∈ observationWindow
  all_goals simp [observedPoint, Set.piecewise, hw, Measure.dirac_apply' _
    (measurableSet_Ioc : MeasurableSet observationWindow)]

theorem fading_process_finite_and_intensity {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hpos : ∀ᵐ u ∂μ, 0 < u)
    (hsecond : (∫⁻ u, ENNReal.ofReal (4 * Real.pi * (detectionRadius β c u) ^ 2) ∂μ) < ⊤) :
    let law := Measure.infinitePi (fun _ : Site => μ)
    (∀ᵐ u ∂law, fadingProcess β c u = Measure.sum (fun z => observedPoint β c z (u z)) ∧
      fadingProcess β c u univ < ⊤) ∧
    (∀ A : Set ℝ, MeasurableSet A → A ⊆ observationWindow →
      (∫⁻ u, fadingProcess β c u A ∂law) = ∑' z : Site, μ (inversePower β c z ⁻¹' A)) := by
  have hrMeas : Measurable (detectionRadius β c) := by
    unfold detectionRadius
    fun_prop
  have hfin : (∑' z : Site, ∫⁻ u, observedPoint β c z u univ ∂μ) < ⊤ := by
    simp_rw [observedPoint_univ]
    have h (z : Site) : μ (inversePower β c z ⁻¹' observationWindow) =
        μ {u | ‖siteCenter z‖ ≤ detectionRadius β c u} := by
      apply measure_congr
      filter_upwards [hpos] with u hu
      exact propext (inversePower_mem_window hβ hc hu z)
    simp_rw [h]
    exact (lattice_detection_sum_le μ hrMeas).trans_lt hsecond
  refine ⟨?_, ?_⟩
  · filter_upwards [superpose_ae_eq_sum (μ := fun _ : Site => μ) (observedPoint β c)
      (measurable_observedPoint β c) hfin] with u hu
    refine ⟨hu, ?_⟩
    change (if (Measure.sum fun i => observedPoint β c i (u i)) univ < ⊤ then
      Measure.sum (fun i => observedPoint β c i (u i)) else 0) univ < ⊤
    split <;> simp_all
  · intro A hA hAW
    change (∫⁻ u, superpose (observedPoint β c) u A
        ∂(Measure.infinitePi (fun _ : Site => μ))) = _
    rw [superpose_intensity (observedPoint β c) (measurable_observedPoint β c) hfin hA]
    simp_rw [observedPoint_intensity μ _ hA hAW]

#print axioms fading_process_finite_and_intensity

/-! ## Total variation and local count coupling -/

noncomputable def totalVariation {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  ⨆ A : {A : Set α // MeasurableSet A}, |μ.real A.val - ν.real A.val|

private lemma tv_bdd {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove (range (fun A : {A : Set α // MeasurableSet A} => |μ.real A.val - ν.real A.val|)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨A, rfl⟩
  have hμ0 : 0 ≤ μ.real A.val := measureReal_nonneg
  have hν0 : 0 ≤ ν.real A.val := measureReal_nonneg
  have hμ1 : μ.real A.val ≤ 1 := measureReal_le_one
  have hν1 : ν.real A.val ≤ 1 := measureReal_le_one
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem event_le_totalVariation {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set α} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ totalVariation μ ν :=
  le_ciSup (tv_bdd μ ν) ⟨A, hA⟩

/-- A measurable event on which two coupled outputs can differ bounds
the total variation of their laws. -/
theorem totalVariation_map_le {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → α}
    (hX : Measurable X) (hY : Measurable Y) {B : Set Ω}
    (hXY : ∀ ω ∉ B, X ω = Y ω) :
    totalVariation (μ.map X) (μ.map Y) ≤ μ.real B := by
  apply ciSup_le
  intro A
  rw [Measure.real, Measure.real, Measure.map_apply hX A.property, Measure.map_apply hY A.property]
  change |μ.real (X ⁻¹' A.val) - μ.real (Y ⁻¹' A.val)| ≤ μ.real B
  let S := X ⁻¹' A.val
  let T := Y ⁻¹' A.val
  have hs : MeasurableSet S := hX A.property
  have ht : MeasurableSet T := hY A.property
  have hst : S \ T ⊆ B := by
    intro ω h
    by_contra hn
    exact h.2 (by simpa only [T, mem_preimage, ← hXY ω hn] using h.1)
  have hts : T \ S ⊆ B := by
    intro ω h
    by_contra hn
    exact h.2 (by simpa only [S, mem_preimage, hXY ω hn] using h.1)
  change |μ.real S - μ.real T| ≤ μ.real B
  have hleft := le_measureReal_diff (μ := μ) (s₁ := S) (s₂ := T) (measure_ne_top μ _)
  have hright := le_measureReal_diff (μ := μ) (s₁ := T) (s₂ := S) (measure_ne_top μ _)
  exact abs_le.2 ⟨by linarith [measureReal_mono (μ := μ) hts],
    by linarith [measureReal_mono (μ := μ) hst]⟩

/-- The countable union bound transports local disagreement bounds to
any measurable output that agrees when all the components agree. -/
theorem totalVariation_map_le_tsum {ι Ω α : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : Ω → α} (hX : Measurable X) (hY : Measurable Y)
    (bad : ι → Set Ω) (q : ι → ℝ)
    (hq : Summable q) (hbad : ∀ i, μ (bad i) ≤ ENNReal.ofReal (q i))
    (hq0 : ∀ i, 0 ≤ q i) (hXY : ∀ ω, (∀ i, ω ∉ bad i) → X ω = Y ω) :
    totalVariation (μ.map X) (μ.map Y) ≤ ∑' i, q i := by
  refine (totalVariation_map_le μ hX hY (B := ⋃ i, bad i) (fun ω h =>
    hXY ω fun i hi => h (mem_iUnion.2 ⟨i, hi⟩))).trans ?_
  have hle := (measure_iUnion_le (μ := μ) bad).trans (ENNReal.tsum_le_tsum hbad)
  rw [← ENNReal.ofReal_tsum_of_nonneg hq0 hq] at hle
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg hq0))

/-- The Bernoulli and Poisson masses differ positively only at one.
This is the exact local error used in the coupling. -/
theorem bernoulli_poisson_excess (p : ℝ≥0) (hp : p ≤ 1) (k : ℕ) :
    max 0 ((if k = 0 then 1 - (p : ℝ) else if k = 1 then (p : ℝ) else 0) -
        poissonPMFReal p k) =
      if k = 1 then (p : ℝ) * (1 - Real.exp (-p)) else 0 := by
  have h0 := p.coe_nonneg
  have hp' : (p : ℝ) ≤ 1 := by exact_mod_cast hp
  rcases k with _ | (_ | k)
  · have h : 1 - (p : ℝ) - Real.exp (-(p : ℝ)) ≤ 0 := by
      linarith [Real.add_one_le_exp (-(p : ℝ))]
    simpa [poissonPMFReal] using max_eq_left h
  · have he : Real.exp (-(p : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    norm_num [poissonPMFReal]
    rw [max_eq_right (by nlinarith [mul_nonneg h0 (sub_nonneg.mpr he)])]
    ring
  · simp only [Nat.succ_ne_zero, Nat.succ_inj, if_false, zero_sub]
    exact max_eq_left (neg_nonpos.mpr poissonPMFReal_nonneg)

theorem bernoulli_poisson_local_bound (p : ℝ≥0) :
    (p : ℝ) * (1 - Real.exp (-p)) ≤ (p : ℝ) ^ 2 := by
  have h := Real.add_one_le_exp (-(p : ℝ))
  calc
    _ ≤ (p : ℝ) * (p : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) p.coe_nonneg
    _ = _ := by ring

#print axioms totalVariation_map_le_tsum
#print axioms bernoulli_poisson_excess






/-- Joint mass of a Poisson count and a Bernoulli detection. All positive
Poisson counts are paired with a detection. The count-zero atom is split. -/
private noncomputable def countCouplingMass (p : ℝ≥0) (k : ℕ) (b : Bool) : ℝ≥0∞ :=
  if k = 0 then
    if b then poissonPMF p 0 - ENNReal.ofReal (1 - (p : ℝ))
    else ENNReal.ofReal (1 - (p : ℝ))
  else if b then poissonPMF p k else 0

private lemma poisson_zero_mass (p : ℝ≥0) :
    poissonPMF p 0 = ENNReal.ofReal (Real.exp (-(p : ℝ))) := by
  change ENNReal.ofReal (poissonPMFReal p 0) = _
  simp [poissonPMFReal]

private lemma countCouplingMass_sum (p : ℝ≥0) (k : ℕ) :
    (∑' b, countCouplingMass p k b) = poissonPMF p k := by
  have h : ENNReal.ofReal (1 - (p : ℝ)) ≤ poissonPMF p 0 := by
    rw [poisson_zero_mass]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(p : ℝ))])
  rw [tsum_bool]
  by_cases hk : k = 0
  · subst k
    simpa [countCouplingMass, add_comm] using tsub_add_cancel_of_le h
  · simp [countCouplingMass, hk]

noncomputable def countCoupling (p : ℝ≥0) : PMF (ℕ × Bool) := by
  let f (x : ℕ × Bool) := countCouplingMass p x.1 x.2
  have h : (∑' x, f x) = 1 := by
    unfold f
    rw [ENNReal.tsum_prod, tsum_congr (countCouplingMass_sum p), PMF.tsum_coe]
  refine ⟨f, ?_⟩
  rw [← h]
  exact ENNReal.summable.hasSum

@[simp] private lemma countCoupling_apply (p : ℝ≥0) (x : ℕ × Bool) :
    countCoupling p x = countCouplingMass p x.1 x.2 := rfl

theorem countCoupling_poisson_marginal (p : ℝ≥0) :
    PMF.map Prod.fst (countCoupling p) = poissonPMF p := by
  ext k
  simp only [PMF.map_apply, countCoupling_apply]
  rw [ENNReal.tsum_prod (f := fun j b =>
    if k = j then countCouplingMass p j b else 0)]
  calc
    _ = ∑' j, if k = j then poissonPMF p j else 0 := by
      apply tsum_congr
      intro j
      by_cases h : k = j <;> simp [h, countCouplingMass_sum]
    _ = poissonPMF p k := by
      rw [tsum_eq_single k]
      · simp
      · intro j hj
        simp [Ne.symm hj]

theorem countCoupling_bernoulli_zero (p : ℝ≥0) :
    (PMF.map Prod.snd (countCoupling p)) false = ENNReal.ofReal (1 - (p : ℝ)) := by
  simp only [PMF.map_apply, countCoupling_apply]
  rw [ENNReal.tsum_prod (f := fun j b =>
    if false = b then countCouplingMass p j b else 0)]
  simp only [tsum_bool, Bool.false_ne_true, ite_false, ite_true, zero_add]
  simp [countCouplingMass, eq_comm]

def detectionCount (b : Bool) : ℕ := if b then 1 else 0

theorem countCoupling_mismatch (p : ℝ≥0) (hp : p ≤ 1) :
    (countCoupling p).toMeasure.real {x | x.1 ≠ detectionCount x.2} =
      (p : ℝ) * (1 - Real.exp (-(p : ℝ))) := by
  classical
  let A : Finset (ℕ × Bool) := {(0, false), (1, true)}
  have hA : {x : ℕ × Bool | x.1 ≠ detectionCount x.2} = (↑A : Set (ℕ × Bool))ᶜ := by
    ext x
    rcases x with ⟨k, _ | _⟩ <;> simp [A, detectionCount]
  have hp' : (p : ℝ) ≤ 1 := by exact_mod_cast hp
  rw [hA, measureReal_compl A.measurableSet, measureReal_univ_eq_one, Measure.real,
    PMF.toMeasure_apply_finset]
  have hpoi : poissonPMF p 1 = ENNReal.ofReal (Real.exp (-(p : ℝ)) * (p : ℝ)) := by
    change ENNReal.ofReal (poissonPMFReal p 1) = _
    simp [poissonPMFReal]
  have hsum : (∑ x ∈ A, countCoupling p x) =
      ENNReal.ofReal (1 - (p : ℝ)) + poissonPMF p 1 := by
    simp [A, countCouplingMass]
  rw [hsum, hpoi, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp'), ENNReal.toReal_ofReal (by positivity)]
  ring

#print axioms countCoupling_poisson_marginal
#print axioms countCoupling_bernoulli_zero
#print axioms countCoupling_mismatch



/-- Independence and continuity from above give the probability of
the joint void event, with the log remainder proved in `void_product`. -/
theorem independent_void_probability {ι : Type*} [Countable ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (A : ∀ i, Set (X i)) (hA : ∀ i, MeasurableSet (A i))
    (p : ι → ℝ) {m : ℝ} (hm : 0 ≤ m) (hm1 : m < 1)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ m) (hps : Summable p)
    (hprob : ∀ i, μ i (A i) = ENNReal.ofReal (p i)) :
    (Measure.infinitePi μ).real {x | ∀ i, x i ∉ A i} =
      Real.exp (-(∑' i, p i) - ∑' i, logDefect (p i)) := by
  classical
  let B (s : Finset ι) : Set (∀ i, X i) := Set.pi (↑s) (fun i => (A i)ᶜ)
  let P := Measure.infinitePi μ
  have hinter : (⋂ s : Finset ι, B s) = {x | ∀ i, x i ∉ A i} := by
    ext x
    simp only [B, mem_iInter, Set.mem_pi, Finset.mem_coe, mem_compl_iff, mem_setOf_eq]
    exact ⟨fun h i => h {i} i (Finset.mem_singleton_self i), fun h _ i _ => h i⟩
  have hmono : Antitone B := fun s t h x hx i hi => hx i (h hi)
  have hlim := tendsto_measure_iInter_atTop (μ := P) (s := B)
    (fun s => (MeasurableSet.pi s.countable_toSet (fun i _ => (hA i).compl)).nullMeasurableSet)
    hmono ⟨∅, measure_ne_top P _⟩
  rw [hinter] at hlim
  have hb (s : Finset ι) : P (B s) = ENNReal.ofReal (∏ i ∈ s, (1 - p i)) := by
    unfold B P
    rw [Measure.infinitePi_pi μ (fun i _ => (hA i).compl),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith [(hp i).2])]
    apply Finset.prod_congr rfl
    intro i _
    have h := (hp i).2.trans hm1.le
    rw [measure_compl (hA i) (measure_ne_top _ _), measure_univ, hprob,
      ENNReal.ofReal_sub 1 (hp i).1, ENNReal.ofReal_one]
  have hprod := (void_product p m hm hm1 hp hps).1
  have hlim' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hprod
  have he := tendsto_nhds_unique hlim (hlim'.congr fun s => (hb s).symm)
  rw [Measure.real, he, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- A lower total-variation bound from a Poisson void probability and
the countable Bernoulli void product in the small-error regime. -/
theorem totalVariation_void_lower {α ι : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set α} (hA : MeasurableSet A) (p : ι → ℝ) {m : ℝ}
    (hm : 0 ≤ m) (hm1 : m < 1) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ m) (hps : Summable p)
    (hq : (∑' i, p i ^ 2) ≤ 1)
    (hμ : μ.real A = Real.exp (-(∑' i, p i) - ∑' i, logDefect (p i)))
    (hν : ν.real A = Real.exp (-(∑' i, p i))) :
    Real.exp (-(∑' i, p i)) / 4 * (∑' i, p i ^ 2) ≤ totalVariation μ ν := by
  let q := ∑' i, p i ^ 2
  let D := ∑' i, logDefect (p i)
  let mean := ∑' i, p i
  have hq0 : 0 ≤ q := tsum_nonneg (fun _ => sq_nonneg _)
  have hD : q / 2 ≤ D := (void_product p m hm hm1 hp hps).2.1
  have hE := Real.exp_le_exp.mpr (neg_le_neg hD)
  have hquad := (exp_void_remainder (show 0 ≤ q / 2 by positivity)).1
  have hsmall : q / 4 ≤ 1 - Real.exp (-D) := by
    have h : q ≤ 1 := hq
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr h)]
  have h := event_le_totalVariation ν μ hA
  rw [show totalVariation ν μ = totalVariation μ ν by
    unfold totalVariation
    simp_rw [abs_sub_comm]] at h
  rw [hμ, hν, sub_eq_add_neg (-mean) D, Real.exp_add] at h
  change |Real.exp (-mean) - Real.exp (-mean) * Real.exp (-D)| ≤ totalVariation μ ν at h
  calc
    Real.exp (-mean) / 4 * q = Real.exp (-mean) * (q / 4) := by ring
    _ ≤ Real.exp (-mean) * (1 - Real.exp (-D)) :=
      mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_sub, mul_one]
      exact (le_abs_self _).trans h

#print axioms independent_void_probability
#print axioms totalVariation_void_lower


/-! ## Marked count coupling -/

section MarkedCoupling

variable {α ι : Type*} [MeasurableSpace α] [Countable ι]

/-- Sum the first `k` atoms of a mark sequence, retaining multiplicities. -/
noncomputable def markedCount (k : ℕ) (marks : ℕ → α) : Measure α :=
  Measure.sum (fun j : ℕ => if j < k then Measure.dirac (marks j) else 0)

lemma measurable_markedCount : Measurable (fun x : ℕ × (ℕ → α) => markedCount x.1 x.2) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [markedCount, Measure.sum_apply _ hA]
  apply Measurable.ennreal_tsum
  intro j
  have hj : MeasurableSet {x : ℕ × (ℕ → α) | j < x.1} :=
    measurableSet_lt measurable_const measurable_fst
  have hdir : Measurable (fun x : ℕ × (ℕ → α) => Measure.dirac (x.2 j)) :=
    Measure.measurable_dirac.comp ((measurable_pi_apply j).comp measurable_snd)
  simpa [Set.piecewise] using (Measure.measurable_coe hA).comp
    (hdir.piecewise hj measurable_const)

abbrev MarkedCouplingSample (α : Type*) := (ℕ × Bool) × (ℕ → α)

noncomputable def markedCouplingLaw (p : ι → ℝ≥0) (κ : ι → Measure α)
    [∀ i, IsProbabilityMeasure (κ i)] : Measure (ι → MarkedCouplingSample α) :=
  Measure.infinitePi (fun i => (countCoupling (p i)).toMeasure.prod
    (Measure.infinitePi (fun _ : ℕ => κ i)))

private noncomputable def bernoulliMarkedSample : MarkedCouplingSample α → Measure α :=
  (fun x : ℕ × (ℕ → α) => markedCount x.1 x.2) ∘
    (fun x => (detectionCount x.1.2, x.2))

private noncomputable def poissonMarkedSample : MarkedCouplingSample α → Measure α :=
  (fun x : ℕ × (ℕ → α) => markedCount x.1 x.2) ∘ (fun x => (x.1.1, x.2))

set_option maxHeartbeats 800000 in
/-- Independent site couplings and shared marks bound the total variation
of the two explicit marked superpositions by the squared detection sum. -/
theorem marked_superposition_tv_upper (p : ι → ℝ≥0) (hp : ∀ i, p i ≤ 1)
    (κ : ι → Measure α) [∀ i, IsProbabilityMeasure (κ i)]
    (hqs : Summable (fun i => (p i : ℝ) ^ 2)) :
    let coupling := markedCouplingLaw p κ
    totalVariation (coupling.map (superpose (fun _ : ι => bernoulliMarkedSample)))
        (coupling.map (superpose (fun _ : ι => poissonMarkedSample))) ≤
      ∑' i, (p i : ℝ) ^ 2 := by
  classical
  let μ (i : ι) := (countCoupling (p i)).toMeasure.prod
    (Measure.infinitePi (fun _ : ℕ => κ i))
  haveI (i : ι) : IsProbabilityMeasure (μ i) := by unfold μ; infer_instance
  let B : ι → Set (ι → MarkedCouplingSample α) :=
    fun i => {ω | (ω i).1.1 ≠ detectionCount (ω i).1.2}
  change totalVariation ((Measure.infinitePi μ).map (superpose _))
    ((Measure.infinitePi μ).map (superpose _)) ≤ _
  have hBern : Measurable (bernoulliMarkedSample : MarkedCouplingSample α → Measure α) := by
    unfold bernoulliMarkedSample
    have hm : Measurable (fun x : MarkedCouplingSample α => detectionCount x.1.2) :=
      (measurable_of_countable detectionCount).comp
        (measurable_snd.comp measurable_fst)
    have hpair : Measurable (fun x : MarkedCouplingSample α => (detectionCount x.1.2, x.2)) :=
      hm.prodMk measurable_snd
    exact (measurable_markedCount (α := α)).comp hpair
  have hPois : Measurable (poissonMarkedSample : MarkedCouplingSample α → Measure α) := by
    unfold poissonMarkedSample
    have hpair : Measurable (fun x : MarkedCouplingSample α => (x.1.1, x.2)) := by fun_prop
    exact (measurable_markedCount (α := α)).comp hpair
  refine totalVariation_map_le_tsum (Measure.infinitePi μ)
    (measurable_superpose _ (fun _ => hBern))
    (measurable_superpose _ (fun _ => hPois))
    B _ hqs ?_ (fun _ => sq_nonneg _) ?_
  · intro i
    let A : Set (ℕ × Bool) := {x | x.1 ≠ detectionCount x.2}
    have hA : MeasurableSet A := (Set.to_countable A).measurableSet
    have hB : B i = (fun x : ι → MarkedCouplingSample α => x i) ⁻¹'
        (A ×ˢ (univ : Set (ℕ → α))) := by
      ext x
      simp [B, A]
    rw [hB, ← Measure.map_apply (measurable_pi_apply i) (hA.prod .univ), infinitePi_eval]
    simp only [μ, Measure.prod_prod, measure_univ, mul_one]
    have he : (countCoupling (p i)).toMeasure A =
        ENNReal.ofReal ((p i : ℝ) * (1 - Real.exp (-(p i : ℝ)))) := by
      rw [← countCoupling_mismatch (p i) (hp i), Measure.real, ENNReal.ofReal_toReal]
      exact measure_ne_top _ _
    rw [he]
    exact ENNReal.ofReal_le_ofReal (bernoulli_poisson_local_bound _)
  · intro ω hω
    have h (i : ι) : bernoulliMarkedSample (ω i) = poissonMarkedSample (ω i) := by
      have hi : (ω i).1.1 = detectionCount (ω i).1.2 := not_not.mp (hω i)
      simp [bernoulliMarkedSample, poissonMarkedSample, Function.comp_def, hi]
    simp only [superpose, h]

end MarkedCoupling

#print axioms marked_superposition_tv_upper

/-- Void probability of the actual fading observation law. The profile
contains the probability of a detection at each lattice site. -/
theorem fading_process_void {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hpos : ∀ᵐ u ∂μ, 0 < u)
    (hsecond : (∫⁻ u, ENNReal.ofReal (4 * Real.pi * (detectionRadius β c u) ^ 2) ∂μ) < ⊤)
    (p : Site → ℝ) {m : ℝ} (hm : 0 ≤ m) (hm1 : m < 1)
    (hp : ∀ z, 0 ≤ p z ∧ p z ≤ m) (hps : Summable p)
    (hprob : ∀ z, μ (inversePower β c z ⁻¹' observationWindow) = ENNReal.ofReal (p z)) :
    let law := (Measure.infinitePi (fun _ : Site => μ)).map (fadingProcess β c)
    law.real {N | N (univ : Set ℝ) = 0} =
      Real.exp (-(∑' z, p z) - ∑' z, logDefect (p z)) := by
  let P := Measure.infinitePi (fun _ : Site => μ)
  let A : Site → Set ℝ := fun z => inversePower β c z ⁻¹' observationWindow
  have hW : MeasurableSet observationWindow := measurableSet_Ioc
  have hA (z : Site) : MeasurableSet (A z) := hW.preimage (measurable_inversePower β c z)
  have hN : Measurable (fadingProcess β c) :=
    measurable_superpose _ (measurable_observedPoint β c)
  have hV : MeasurableSet {N : Measure ℝ | N (univ : Set ℝ) = 0} :=
    (measurableSet_singleton (0 : ℝ≥0∞)).preimage (Measure.measurable_coe .univ)
  change (P.map (fadingProcess β c)).real _ = _
  rw [Measure.real, Measure.map_apply hN hV]
  have hv : P (fadingProcess β c ⁻¹' {N | N (univ : Set ℝ) = 0}) =
      P {u | ∀ z, u z ∉ A z} := by
    apply measure_congr
    filter_upwards [(fading_process_finite_and_intensity hβ hc μ hpos hsecond).1] with u hu
    apply propext
    change fadingProcess β c u univ = 0 ↔ ∀ z, u z ∉ A z
    rw [hu.1, Measure.sum_apply_eq_zero]
    refine forall_congr' fun z => ?_
    classical
    simp only [A, observedPoint, Set.piecewise, mem_preimage]
    by_cases h : inversePower β c z (u z) ∈ observationWindow <;> simp [h]
  rw [hv]
  exact independent_void_probability (fun _ : Site => μ) A hA p hm hm1 hp hps hprob

#print axioms fading_process_void

end WirelessFading
