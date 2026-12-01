import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! The infinite recurrence and exact vertical sections of the level-zero
projection. Index 0 of a lane here denotes actual level 1. -/

namespace B02

open Set Filter
open scoped Topology

noncomputable def b (n : ℕ) : ℝ := 1 - (1/2 : ℝ) ^ (n + 2)

theorem b_bounds (n : ℕ) : 0 < b n ∧ b n ≤ 1 := by
  unfold b
  rw [pow_add]
  have h₀ : 0 ≤ (1/2 : ℝ) ^ n := by positivity
  have h₁ : (1/2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  norm_num
  linarith

theorem b_limit : Tendsto b atTop (𝓝 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) < 1)
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h' := h1.sub (h.mul_const ((1/2 : ℝ) ^ 2))
  unfold b
  simp_rw [pow_add]
  simpa using h'

def Lane (y : ℝ) (s : ℕ → ℝ) : Prop :=
  (∀ n, s n ∈ Icc 0 1) ∧
  ∀ n, s n - y = (b n / b (n + 1)) * (s (n + 1) - y)

theorem affine_lane_iff {y : ℝ} {s : ℕ → ℝ} (hy : y ∈ Icc 0 1) :
    Lane y s ↔ ∃ u ∈ Icc 0 1, ∀ n, s n = (1 - b n) * y + b n * u := by
  constructor
  · rintro ⟨hs, hrec⟩
    let u := y + (s 0 - y) / b 0
    have hnext (n : ℕ) : (s n - y) / b n = (s (n + 1) - y) / b (n + 1) := by
      rw [hrec n]
      field_simp [(b_bounds n).1.ne', (b_bounds (n + 1)).1.ne']
      ring
    have hr (n : ℕ) : (s n - y) / b n = (s 0 - y) / b 0 := by
      induction n with
      | zero => rfl
      | succ n ih => exact (hnext n).symm.trans ih
    have heq (n : ℕ) : s n = (1 - b n) * y + b n * u := by
      have h := (div_eq_iff (b_bounds n).1.ne').mp (hr n)
      dsimp [u]
      linarith [h]
    have ht : Tendsto s atTop (𝓝 u) := by
      have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have h := ((h1.sub b_limit).mul_const y).add (b_limit.mul_const u)
      have hsEq : s = fun n => (1 - b n) * y + b n * u := funext heq
      rw [hsEq]
      simpa using h
    exact ⟨u, isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall hs), heq⟩
  · rintro ⟨u, hu, heq⟩
    refine ⟨fun n => ?_, fun n => ?_⟩
    · rcases b_bounds n with ⟨hb, hb'⟩
      rw [heq]
      exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hb') hy.1)
        (mul_nonneg hb.le hu.1), by
        calc
          _ ≤ (1 - b n) * 1 + b n * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.mpr hb'))
              (mul_le_mul_of_nonneg_left hu.2 hb.le)
          _ = 1 := by ring⟩
    · rw [heq n, heq (n + 1)]
      field_simp [(b_bounds (n + 1)).1.ne']
      ring

noncomputable def xBase (z w : ℝ) : ℝ := 1/2 + (z + w)/4

noncomputable def yBase (x z w : ℝ) : ℝ :=
  1/8 + x/8 + z/8 + w^2/4 + 3*z*w/8

noncomputable def P (t z : ℝ) : ℝ :=
  3/16 + t/32 + t^2/4 + ((1-t)*z-z^2)/8

def Projection (x y : ℝ) : Prop :=
  x ∈ Icc 0 1 ∧ y ∈ Icc 0 1 ∧
    ∃ sx sy : ℕ → ℝ, Lane y sx ∧ Lane y sy ∧
      x = xBase (sx 0) (sy 0) ∧ y = yBase x (sx 0) (sy 0)

theorem projection_iff (x y : ℝ) :
    Projection x y ↔
      x ∈ Icc 0 1 ∧ y ∈ Icc 0 1 ∧
        ∃ z w : ℝ, z ∈ Icc (y/4) (y/4 + 3/4) ∧
          w ∈ Icc (y/4) (y/4 + 3/4) ∧ x = xBase z w ∧ y = P (z+w) z := by
  have hb : b 0 = 3/4 := by norm_num [b]
  constructor
  · rintro ⟨hx, hy, sx, sy, hxLane, hyLane, hX, hY⟩
    obtain ⟨u, hu, hsu⟩ := (affine_lane_iff hy).mp hxLane
    obtain ⟨v, hv, hsv⟩ := (affine_lane_iff hy).mp hyLane
    refine ⟨hx, hy, sx 0, sy 0, ?_, ?_, hX, ?_⟩
    · rw [hsu, hb]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rw [hsv, hb]
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · rw [hY, hX]
      unfold yBase xBase P
      ring
  · rintro ⟨hx, hy, z, w, hz, hw, hX, hY⟩
    let u := (z-y/4)/(3/4)
    let v := (w-y/4)/(3/4)
    let sx := fun n => (1 - b n) * y + b n * u
    let sy := fun n => (1 - b n) * y + b n * v
    have hu : u ∈ Icc 0 1 := ⟨by dsimp [u]; linarith [hz.1],
      by dsimp [u]; linarith [hz.2]⟩
    have hv : v ∈ Icc 0 1 := ⟨by dsimp [v]; linarith [hw.1],
      by dsimp [v]; linarith [hw.2]⟩
    have hsz : sx 0 = z := by dsimp [sx, u]; rw [hb]; ring
    have hsw : sy 0 = w := by dsimp [sy, v]; rw [hb]; ring
    refine ⟨hx, hy, sx, sy, (affine_lane_iff hy).mpr ⟨u, hu, fun _ => rfl⟩,
      (affine_lane_iff hy).mpr ⟨v, hv, fun _ => rfl⟩, ?_, ?_⟩
    · simpa [hsz, hsw] using hX
    · rw [hsz, hsw, hX, hY]
      unfold yBase xBase P
      ring

noncomputable def apex (t : ℝ) : ℝ := (1-t)/2

private theorem apex_identity (t z : ℝ) :
    P t z = P t (apex t) - (z - apex t)^2/8 := by
  unfold P apex
  ring

private theorem p_local_bounds {t z : ℝ} (ht : t ∈ Ioo (7/16) (9/16))
    (hz : z ∈ Icc 0 t) : P t z ∈ Ioo 0 (1/2) := by
  have hp : P t z = yBase (xBase z (t-z)) z (t-z) := by
    unfold P xBase yBase
    ring
  have ht₀ : 0 < t := by linarith [ht.1]
  have ht₁ : t < 1 := by linarith [ht.2]
  have hz₀ := hz.1
  have hw₀ := sub_nonneg.mpr hz.2
  constructor
  · rw [hp]
    unfold yBase xBase
    positivity
  · rw [apex_identity t z]
    have hts : t^2 ≤ (9/16 : ℝ)^2 := by
      gcongr
      exact ht.2.le
    have has : (1-t)^2 ≤ (1 : ℝ)^2 := by
      gcongr <;> linarith
    unfold P apex
    nlinarith [ht.2, sq_nonneg (z - (1-t)/2)]

noncomputable def leftGap (t z : ℝ) : ℝ := z - P t z/4
noncomputable def rightGap (t z : ℝ) : ℝ := t - z - P t z/4

private theorem gap_monotone {t : ℝ} (ht : t ∈ Ioo (7/16) (9/16)) :
    StrictMonoOn (leftGap t) (Icc 0 t) ∧ StrictAntiOn (rightGap t) (Icc 0 t) := by
  constructor <;> intro a ha c hc hac
  · have h : leftGap t c - leftGap t a = (c-a)*(1-(1-t-a-c)/32) := by
      unfold leftGap P
      ring
    have hpos : 0 < 1-(1-t-a-c)/32 := by linarith [ht.1, ha.1, hc.1]
    exact sub_pos.mp (h ▸ mul_pos (sub_pos.mpr hac) hpos)
  · have h : rightGap t a - rightGap t c = (c-a)*(1+(1-t-a-c)/32) := by
      unfold rightGap P
      ring
    have hpos : 0 < 1+(1-t-a-c)/32 := by linarith [ht.2, ha.2, hc.2]
    exact sub_pos.mp (h ▸ mul_pos (sub_pos.mpr hac) hpos)

private theorem local_witness_iff {t y : ℝ} (ht : t ∈ Ioo (7/16) (9/16)) :
    Projection (1/2+t/4) y ↔
      ∃ z ∈ Icc 0 t, 0 ≤ leftGap t z ∧ 0 ≤ rightGap t z ∧ y = P t z := by
  rw [projection_iff]
  constructor
  · rintro ⟨_, hy, z, w, hz, hw, hx, hp⟩
    have hsum : z+w=t := by unfold xBase at hx; linarith
    rw [hsum] at hp
    refine ⟨z, ⟨by linarith [hy.1, hz.1], by linarith [hy.1, hw.1]⟩, ?_, ?_, hp⟩
    · unfold leftGap
      linarith [hz.1]
    · unfold rightGap
      linarith [hw.1]
  · rintro ⟨z, hz, hl, hr, rfl⟩
    have hp := p_local_bounds ht hz
    unfold leftGap at hl
    unfold rightGap at hr
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨hp.1.le, by linarith [hp.2]⟩,
      z, t-z, ⟨by linarith, by linarith [hz.2, ht.2, hp.1]⟩,
      ⟨by linarith, by linarith [hz.1, ht.2, hp.1]⟩, ?_, ?_⟩
    · unfold xBase
      ring
    · congr 1
      ring

/-- The exact image of every vertical slice in an open interval around the corner. -/
theorem local_projection_section {t : ℝ} (ht : t ∈ Ioo (7/16) (9/16)) :
    ∃ l r : ℝ, l ∈ Ioo 0 (apex t) ∧ r ∈ Ioo (apex t) t ∧
      leftGap t l = 0 ∧ rightGap t r = 0 ∧
      ∀ y, Projection (1/2+t/4) y ↔
        y ∈ Icc (min (P t l) (P t r)) (P t (apex t)) := by
  have ht₀ : 0 < t := by linarith [ht.1]
  have ha₀ : 1/8 < apex t := by unfold apex; linarith [ht.2]
  have ha₁ : 1/8 < t - apex t := by unfold apex; linarith [ht.1]
  have ha : apex t ∈ Icc 0 t := ⟨by linarith, by linarith⟩
  have hP := p_local_bounds ht ha
  have hl₀ : leftGap t 0 < 0 := by
    unfold leftGap
    linarith [(p_local_bounds ht (left_mem_Icc.mpr ht₀.le)).1]
  have hr₁ : rightGap t t < 0 := by
    unfold rightGap
    linarith [(p_local_bounds ht (right_mem_Icc.mpr ht₀.le)).1]
  have hla : 0 < leftGap t (apex t) := by unfold leftGap; linarith [hP.2]
  have hra : 0 < rightGap t (apex t) := by unfold rightGap; linarith [hP.2]
  have cl : Continuous (leftGap t) := by unfold leftGap P; fun_prop
  have cr : Continuous (rightGap t) := by unfold rightGap P; fun_prop
  obtain ⟨l, hl, hl_eq⟩ := intermediate_value_Icc ha.1 cl.continuousOn
    (show 0 ∈ Icc (leftGap t 0) (leftGap t (apex t)) from ⟨hl₀.le, hla.le⟩)
  obtain ⟨r, hr, hr_eq⟩ := intermediate_value_Icc' ha.2 cr.continuousOn
    (show 0 ∈ Icc (rightGap t t) (rightGap t (apex t)) from ⟨hr₁.le, hra.le⟩)
  have hl' : l ∈ Ioo 0 (apex t) := ⟨hl.1.lt_of_ne (fun h => by
    linarith [congrArg (leftGap t) h]),
    hl.2.lt_of_ne (fun h => by linarith [congrArg (leftGap t) h])⟩
  have hr' : r ∈ Ioo (apex t) t := ⟨hr.1.lt_of_ne (fun h => by
    linarith [congrArg (rightGap t) h]),
    hr.2.lt_of_ne (fun h => by linarith [congrArg (rightGap t) h])⟩
  have h_l : l ∈ Icc 0 t := ⟨hl.1, hl.2.trans ha.2⟩
  have h_r : r ∈ Icc 0 t := ⟨ha.1.trans hr.1, hr.2⟩
  obtain ⟨mono, anti⟩ := gap_monotone ht
  have feasible {z : ℝ} (hz : z ∈ Icc 0 t) :
      (0 ≤ leftGap t z ∧ 0 ≤ rightGap t z) ↔ z ∈ Icc l r := by
    constructor
    · rintro ⟨hL, hR⟩
      refine ⟨le_of_not_gt (fun h => ?_), le_of_not_gt (fun h => ?_)⟩
      · have := mono hz h_l h
        linarith
      · have := anti h_r hz h
        linarith
    · intro h
      exact ⟨hl_eq ▸ mono.monotoneOn h_l hz h.1,
        hr_eq ▸ anti.antitoneOn hz h_r h.2⟩
  refine ⟨l, r, hl', hr', hl_eq, hr_eq, fun y => ?_⟩
  rw [local_witness_iff ht]
  have cp : Continuous (P t) := by unfold P; fun_prop
  constructor
  · rintro ⟨z, hz, hL, hR, rfl⟩
    have hm := (feasible hz).mp ⟨hL, hR⟩
    refine ⟨?_, by rw [apex_identity t z]; linarith [sq_nonneg (z-apex t)]⟩
    rcases le_total z (apex t) with hza | haz
    · apply (min_le_left _ _).trans
      rw [apex_identity t l, apex_identity t z]
      have hsq : (apex t-z)^2 ≤ (apex t-l)^2 := by
        apply pow_le_pow_left₀ (sub_nonneg.mpr hza) (by linarith [hm.1])
      nlinarith
    · apply (min_le_right _ _).trans
      rw [apex_identity t r, apex_identity t z]
      have hsq : (z-apex t)^2 ≤ (r-apex t)^2 := by
        apply pow_le_pow_left₀ (sub_nonneg.mpr haz) (by linarith [hm.2])
      linarith
  · intro hy
    suffices h : y ∈ P t '' Icc l r by
      obtain ⟨z, hz, rfl⟩ := h
      have hzt : z ∈ Icc 0 t := ⟨h_l.1.trans hz.1, hz.2.trans h_r.2⟩
      exact ⟨z, hzt, (feasible hzt).mpr hz |>.1, (feasible hzt).mpr hz |>.2, rfl⟩
    rcases le_total (P t l) (P t r) with hmin | hmin
    · rw [min_eq_left hmin] at hy
      obtain ⟨z, hz, hzy⟩ := intermediate_value_Icc hl.2 cp.continuousOn hy
      exact ⟨z, ⟨hz.1, hz.2.trans hr.1⟩, hzy⟩
    · rw [min_eq_right hmin] at hy
      obtain ⟨z, hz, hzy⟩ := intermediate_value_Icc' hr.1 cp.continuousOn hy
      exact ⟨z, ⟨hl.2.trans hz.1, hz.2⟩, hzy⟩

theorem endpoint_difference (t y : ℝ) :
    P t (t-y/4) - P t (y/4) = (t-y/2)*(1/8-t/4) := by
  unfold P
  ring

theorem crossing_height {y : ℝ} (h : y = P (1/2) (y/4)) (hy : 0 ≤ y) :
    y = Real.sqrt 4003 - 63 := by
  have h' : y * y + 126 * y - 34 = 0 := by
    have hp : P (1/2) (y/4) = 17/64 + y/64 - y^2/128 := by unfold P; ring
    rw [hp] at h
    linarith
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (4003 : ℝ))
  have hs₀ := Real.sqrt_nonneg (4003 : ℝ)
  have hfactor : (y+63-Real.sqrt 4003) * (y+63+Real.sqrt 4003) = 0 := by
    linear_combination h' - hs
  have hsum : 0 < y + 63 + Real.sqrt 4003 := by positivity
  rcases mul_eq_zero.mp hfactor with hzero | hzero
  · linarith
  · linarith

theorem corner_is_projected : Projection (5/8) (Real.sqrt 4003 - 63) := by
  have ht : (1/2 : ℝ) ∈ Ioo (7/16) (9/16) := by norm_num
  obtain ⟨l, r, hl, _, hL, _, hsec⟩ := local_projection_section ht
  have hlt : l ∈ Icc 0 (1/2) :=
    ⟨hl.1.le, hl.2.le.trans (by norm_num [apex])⟩
  have hy := p_local_bounds ht hlt
  have hparam : l = P (1/2) l / 4 := by unfold leftGap at hL; linarith
  have hheight := crossing_height (congrArg (P (1/2)) hparam) hy.1.le
  have hmax : P (1/2) l ≤ P (1/2) (apex (1/2)) := by
    rw [apex_identity (1/2) l]
    linarith [sq_nonneg (l-apex (1/2))]
  have hx : (1 / 2 : ℝ) + (1 / 2) / 4 = 5 / 8 := by norm_num
  rw [← hheight, ← hx]
  exact (hsec (P (1/2) l)).mpr ⟨min_le_left _ _, hmax⟩

theorem corner_excludes_binary {y u v : ℝ} (hy : y ∈ Ioo 0 (1/2))
    (hs : 1/2 = y/2 + (3/4)*(u+v))
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) : False := by
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at hs <;>
    linarith [hy.1, hy.2]

#print axioms affine_lane_iff
#print axioms projection_iff
#print axioms local_projection_section
#print axioms endpoint_difference
#print axioms crossing_height
#print axioms corner_is_projected
#print axioms corner_excludes_binary

end B02
