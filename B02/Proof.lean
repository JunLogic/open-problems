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

noncomputable section
open Filter Set Topology
namespace B02

inductive Kind where
  | x | y | lane (phase : Bool) (index : ℕ)
  deriving DecidableEq

open Kind
abbrev Vec := Kind → ℝ

def advance (n : ℕ) : ℝ := b n / b (n+1)

lemma advancing (n : ℕ) : 0 < advance n ∧ advance n < 1 := by
  refine ⟨div_pos (b_bounds n).1 (b_bounds _).1, (div_lt_one (b_bounds _).1).2 ?_⟩
  unfold b
  rw [show n+1+2=n+2+1 by omega, pow_succ _ (n+2)]
  linarith only [show 0 < (1/2:ℝ)^(n+2) by positivity]

def law : Kind → List (ℝ × List Kind)
  | x => [(1/2,[]),(1/4,[lane false 0]),(1/4,[lane true 0])]
  | y => [(1/8,[]),(1/8,[x]),(1/8,[lane false 0]),
          (1/4,[lane true 0,lane true 0]),(3/8,[lane false 0,lane true 0])]
  | lane c n => [(advance n,[lane c (n+1)]),(1-advance n,[y])]

def level : Kind → ℕ
  | x | y => 0
  | lane _ n => n+1

theorem law_valid (i : Kind) :
    ((law i).map Prod.fst).sum = 1 ∧ ∀ z ∈ law i, 0 < z.1 ∧ z.2.length ≤ 2 ∧
      ∀ j ∈ z.2, level j ≤ level i + 1 := by
  cases i with
  | x | y => norm_num [law, level]
  | lane c n => simp [law, level,(advancing n).1,(advancing n).2,sub_pos]

def Edge (i j : Kind) : Prop := ∃ z ∈ law i, j ∈ z.2

theorem irreducible (i j : Kind) : Relation.ReflTransGen Edge i j := by
  have toY (s : Kind) : Relation.ReflTransGen Edge s y := by
    cases s with
    | x =>
      exact (Relation.ReflTransGen.single (show Edge x (lane false 0) by simp [Edge,law])).tail
        (by simp [Edge,law])
    | y => exact .refl
    | lane c n => exact .single (by simp [Edge,law])
  apply (toY i).trans
  cases j with
  | x => exact .single (by simp [Edge,law])
  | y => exact .refl
  | lane c n =>
    induction n with
    | zero => cases c <;> exact .single (by simp [Edge,law])
    | succ n ih => exact ih.tail (by simp [Edge,law])

def G (w : Vec) : Vec
  | x => xBase (w (lane false 0)) (w (lane true 0))
  | y => yBase (w x) (w (lane false 0)) (w (lane true 0))
  | lane c n => advance n * w (lane c (n+1)) + (1-advance n)*w y

theorem pgf (w : Vec) (i : Kind) :
    G w i = ((law i).map fun z => z.1 * (z.2.map w).prod).sum := by
  cases i <;> simp [G,law,xBase,yBase] <;> ring

def Cube (w : Vec) : Prop := ∀ i, w i ∈ Icc 0 1
variable {u v : Vec}

lemma G_mono (hu : Cube u) (hv : Cube v) (h : u ≤ v) : G u ≤ G v := by
  intro i
  have h₁ := (hu (lane true 0)).1
  have h₂ := (hu (lane false 0)).1
  have h₃ := (hv (lane true 0)).1
  cases i with
  | x => simp only [G,xBase]; gcongr <;> apply h
  | y =>
    simp only [G,yBase]
    gcongr <;> try apply h
    exact mul_nonneg (by norm_num) (hv _).1
  | lane c n =>
    have ha := (advancing n).1
    have hb := sub_pos.mpr (advancing n).2
    simp only [G]; gcongr <;> apply h

lemma C_const (k : ℝ) (hk : k ∈ Icc (0:ℝ) 1) : Cube (fun _ => k) := fun _ => hk

lemma G_cube (hu : Cube u) : Cube (G u) := by
  intro i
  constructor
  · apply le_trans _ (G_mono (C_const 0 (by norm_num)) hu (fun j => (hu j).1) i)
    cases i <;> norm_num [G,xBase,yBase]
  · apply le_trans (G_mono hu (C_const 1 (by norm_num)) (fun j => (hu j).2) i)
    cases i <;> norm_num [G,xBase,yBase]

lemma G_cont : Continuous G := by
  apply continuous_pi
  intro i
  cases i <;> simp only [G,xBase,yBase] <;> fun_prop

/- H A k avoids A in generations 0 through k-1. -/
open scoped Classical in
def mask (A : Set Kind) (w : Vec) (i : Kind) : ℝ := if i ∈ A then 0 else G w i

def H (A : Set Kind) : ℕ → Vec
  | 0 => fun _ => 1
  | k+1 => mask A (H A k)

def q0 (A : Set Kind) (i : Kind) : ℝ := ⨅ k, H A k i

def shift (n : ℕ) (w : Vec) : Vec := G^[n] w
def stage (A : Set Kind) (n : ℕ) : Vec := shift n (q0 A)
def extinction (A : Set Kind) (i : Kind) : ℝ := ⨆ n, stage A n i

variable (A : Set Kind)

lemma H_cube (k : ℕ) : Cube (H A k) := by
  induction k with
  | zero => exact C_const 1 (by norm_num)
  | succ k ih =>
    intro i
    rw [H,mask]
    split
    · norm_num
    · exact G_cube ih i

lemma H_anti : Antitone (H A) := by
  apply antitone_nat_of_succ_le
  intro k
  induction k with
  | zero => exact fun i => (H_cube A 1 i).2
  | succ k ih =>
    change mask A (H A (k+1)) ≤ mask A (H A k)
    intro i
    unfold mask
    split
    · exact le_rfl
    · exact G_mono (H_cube A _) (H_cube A _) ih i

lemma H_limit : Tendsto (H A) atTop (𝓝 (q0 A)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_atTop_ciInf (f := fun k => H A k i) (fun _ _ h => H_anti A h i)
  exact ⟨0, by rintro _ ⟨k,rfl⟩; exact (H_cube A k i).1⟩

lemma q0_cube : Cube (q0 A) :=
  fun i => isClosed_Icc.mem_of_tendsto (tendsto_pi_nhds.mp (H_limit A) i)
    (Eventually.of_forall (fun k => H_cube A k i))

lemma q0_eq : q0 A = mask A (q0 A) := by
  have hc : Continuous (mask A) := by
    apply continuous_pi
    intro i
    unfold mask
    by_cases hi : i ∈ A
    · simp only [if_pos hi]; exact continuous_const
    · simp only [if_neg hi]; exact (continuous_apply i).comp G_cont
  exact tendsto_nhds_unique ((H_limit A).comp (tendsto_add_atTop_nat 1))
    ((hc.tendsto _).comp (H_limit A))

lemma stage_succ (n : ℕ) : stage A (n+1) = G (stage A n) := by
  simp only [stage,shift,Function.iterate_succ_apply']

lemma stage_cube (n : ℕ) : Cube (stage A n) := by
  induction n with
  | zero => exact q0_cube A
  | succ n ih => rw [stage_succ]; exact G_cube ih

lemma stage_mono : Monotone (stage A) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    rw [stage_succ]
    change q0 A ≤ G (q0 A)
    intro i
    conv => lhs; rw [q0_eq A, mask]
    split
    · exact (G_cube (q0_cube A) i).1
    · exact le_rfl
  | succ n ih =>
    rw [stage_succ A (n+1)]
    exact (stage_succ A n).le.trans (G_mono (stage_cube A n) (stage_cube A _) ih)

/-- The inner limit is the probability of no A from generation n on.
The outer limit is the probability of eventual absence. -/
theorem window_limits :
    (∀ n, Tendsto (fun k => shift n (H A k)) atTop (𝓝 (stage A n))) ∧
    Tendsto (stage A) atTop (𝓝 (extinction A)) := by
  constructor
  · intro n
    exact ((G_cont.iterate n).tendsto _).comp (H_limit A)
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_atTop_ciSup (f := fun n => stage A n i) (fun _ _ h => stage_mono A h i)
    exact ⟨1, by rintro _ ⟨n,rfl⟩; exact (stage_cube A n i).2⟩

lemma extinction_cube : Cube (extinction A) :=
  fun i => isClosed_Icc.mem_of_tendsto (tendsto_pi_nhds.mp (window_limits A).2 i)
    (Eventually.of_forall (fun n => stage_cube A n i))

theorem extinction_fixed : extinction A = G (extinction A) := by
  have h := (window_limits A).2
  exact tendsto_nhds_unique (h.comp (tendsto_add_atTop_nat 1))
    (((G_cont.tendsto _).comp h).congr' (Eventually.of_forall fun n => (stage_succ A n).symm))

lemma step_b (n : ℕ) : advance n * b (n+1) = b n := div_mul_cancel₀ _ (b_bounds _).1.ne'

lemma upper_step (c : Bool) (n : ℕ) (hu : Cube u)
    (h : u (lane c (n+1)) ≤ 1-b (n+1)) : G u (lane c n) ≤ 1-b n := by
  rw [G]
  linarith only [step_b n,mul_le_mul_of_nonneg_left h (advancing n).1.le,
    mul_le_mul_of_nonneg_left (hu y).2 (sub_nonneg.mpr (advancing n).2.le)]

lemma q0_upper (c : Bool) (n k : ℕ) (hk : lane c (n+k) ∈ A) :
    q0 A (lane c n) ≤ 1-b n := by
  induction k generalizing n with
  | zero =>
    rw [Nat.add_zero] at hk
    rw [q0_eq A,mask,if_pos hk]
    exact sub_nonneg.mpr (b_bounds _).2
  | succ k ih =>
    have h := ih (n+1) (by rw [show n+1+k = n+(k+1) by omega]; exact hk)
    conv => lhs; rw [q0_eq A,mask]
    split
    · exact sub_nonneg.mpr (b_bounds _).2
    · exact upper_step c n (q0_cube A) h

lemma q0_lower (c : Bool) (n : ℕ) (hn : ∀ j ≥ n, lane c j ∉ A) :
    b n ≤ q0 A (lane c n) := by
  apply ge_of_tendsto (tendsto_pi_nhds.mp (H_limit A) (lane c n))
  apply Eventually.of_forall
  intro k
  induction k generalizing n with
  | zero => exact (b_bounds n).2
  | succ k ih =>
    rw [H,mask,if_neg (hn n le_rfl),G]
    apply le_add_of_le_of_nonneg
    · exact (step_b n).symm.le.trans (mul_le_mul_of_nonneg_left
        (ih (n+1) (fun j hj => hn j (by omega))) (advancing n).1.le)
    · exact mul_nonneg (sub_nonneg.mpr (advancing n).2.le) (H_cube A k y).1

def Quiet (c : Bool) := ∃ n : ℕ, ∀ j ≥ n, lane c j ∉ A
open scoped Classical in
def flag (c : Bool) : ℝ := if Quiet A c then 1 else 0

lemma flag_binary (c : Bool) : flag A c = 0 ∨ flag A c = 1 := by
  unfold flag; split <;> simp

theorem extinction_limit (c : Bool) :
    Tendsto (fun n => extinction A (lane c n)) atTop (𝓝 (flag A c)) := by
  unfold flag
  split
  next h =>
    obtain ⟨n,hn⟩ := h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' b_limit tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop n] with k hk
      have h₀ := q0_lower A c k (fun j hj => hn j (hk.trans hj))
      exact ge_of_tendsto (tendsto_pi_nhds.mp (window_limits A).2 (lane c k))
        (Eventually.of_forall fun l => h₀.trans (stage_mono A (Nat.zero_le l) _))
    · exact Eventually.of_forall (fun n => (extinction_cube A _).2)
  next h =>
    unfold Quiet at h
    push_neg at h
    have h₀ (i n : ℕ) : stage A i (lane c n) ≤ 1-b n := by
      induction i generalizing n with
      | zero =>
        obtain ⟨j,hj,hj'⟩ := h n
        exact q0_upper A c n (j-n) (by rw [Nat.add_sub_of_le hj]; exact hj')
      | succ i ih =>
        rw [stage_succ]
        exact upper_step c n (stage_cube A i) (ih (n+1))
    have t := b_limit.const_sub 1
    rw [sub_self] at t
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    · exact fun n => (extinction_cube A _).1
    · intro n
      exact le_of_tendsto (tendsto_pi_nhds.mp (window_limits A).2 (lane c n))
        (Eventually.of_forall fun i => h₀ i n)

lemma fixed_lane (h : Cube u) (he : u = G u) (c : Bool) :
    Lane (u y) (fun n => u (lane c n)) := by
  refine ⟨fun n => h _,fun n => ?_⟩
  have hl := congrFun he (lane c n)
  rw [G,advance] at hl
  dsimp only
  linear_combination hl

/-- Equivalence with the coordinate projection of the actual infinite PGF. -/
theorem fixed_projection (s t : ℝ) :
    Projection s t ↔ ∃ u, Cube u ∧ u = G u ∧ u x = s ∧ u y = t := by
  constructor
  · rintro ⟨hs,ht,X,Y,hX,hY,h₁,h₂⟩
    let w : Vec := fun i => match i with
      | x => s
      | y => t
      | lane false n => X n
      | lane true n => Y n
    refine ⟨w,?_,?_,rfl,rfl⟩
    · rintro (_|_|⟨c,n⟩)
      · exact hs
      · exact ht
      · cases c
        · exact hX.1 n
        · exact hY.1 n
    · funext i
      cases i with
      | x => exact h₁
      | y => exact h₂
      | lane c n =>
        cases c <;> simp only [G,w,advance]
        · linear_combination hX.2 n
        · linear_combination hY.2 n
  · rintro ⟨v,h,hg,rfl,rfl⟩
    exact ⟨h x,h y,_,_,fixed_lane h hg false,fixed_lane h hg true,congrFun hg x,congrFun hg y⟩

theorem extinction_tail (c : Bool) (n : ℕ) :
    extinction A (lane c n) = (1-b n) * extinction A y + b n * flag A c := by
  have hw := extinction_cube A
  obtain ⟨v,_,hv⟩ := (affine_lane_iff (hw y)).mp (fixed_lane hw (extinction_fixed A) c)
  have t : Tendsto (fun n => extinction A (lane c n)) atTop (𝓝 v) := by
    have l := ((b_limit.const_sub 1).mul_const (extinction A y)).add (b_limit.mul_const v)
    simp only [sub_self,zero_mul,one_mul,zero_add] at l
    exact l.congr' (Eventually.of_forall fun n => (hv n).symm)
  rw [← tendsto_nhds_unique t (extinction_limit A c)]
  exact hv n

theorem extinction_lines :
    extinction A x - extinction A y / 8 = 1/2 + 3/16 * (flag A false + flag A true) := by
  have he := congrFun (extinction_fixed A) x
  rw [G,xBase,extinction_tail,extinction_tail,show b 0 = 3/4 by norm_num [b]] at he
  linarith

/-- A whole open strip around the corner is disjoint from every extinction vector. -/
theorem forbidden_strip :
    extinction A x - extinction A y / 8 ∉ Ioo (1/2:ℝ) (11/16) := by
  rw [extinction_lines]
  rcases flag_binary A false with h|h <;> rcases flag_binary A true with k|k <;>
    norm_num [h,k]

#print axioms law_valid
#print axioms irreducible
#print axioms pgf
#print axioms fixed_projection
#print axioms window_limits
#print axioms extinction_fixed
#print axioms extinction_tail
#print axioms forbidden_strip
end B02
end
