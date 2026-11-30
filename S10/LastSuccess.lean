import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact

/-! S10. The polynomial model encodes randomized acceptance at the
    histories listed in the note, with mandatory final acceptance.
    The statements are over all real success probabilities in [0,1].
    The closure lemma identifies the uniform regret bounds on the
    closed and open parameter intervals. -/
namespace LastSuccess

open Set
noncomputable section

def v2 (p : ℝ) : ℝ := max p (2*p*(1-p))
def w2 (q p : ℝ) : ℝ := p + q*p*(1-2*p)
def regret2 (q p : ℝ) : ℝ := v2 p - w2 q p

theorem oracle2 (p : ℝ) (h0 : 0 ≤ p) (_h1 : p ≤ 1) :
    p * max (1-p) p + (1-p)*p = v2 p := by
  by_cases h : p ≤ 1/2
  · have hn := mul_nonneg h0 (show 0 ≤ 1-2*p by linarith)
    simp only [v2, max_eq_left (show p ≤ 1-p by linarith),
      max_eq_right (show p ≤ 2*p*(1-p) by nlinarith)]
    ring
  · have hn := mul_nonneg h0 (show 0 ≤ 2*p-1 by linarith)
    simp only [v2, max_eq_right (show 1-p ≤ p by linarith),
      max_eq_left (show 2*p*(1-p) ≤ p by nlinarith)]
    ring

theorem horizonTwo :
    (∀ p ∈ Icc (0:ℝ) 1, regret2 (1/9) p ≤ 1/9) ∧
    (∀ q ∈ Icc (0:ℝ) 1, ∃ p ∈ Icc (0:ℝ) 1, 1/9 ≤ regret2 q p) := by
  constructor
  · intro p ⟨h0,h1⟩
    unfold regret2 v2 w2
    rcases le_total p (1/2) with hp|hp
    · have hn := mul_nonneg h0 (show 0 ≤ 1-2*p by linarith)
      rw [max_eq_right (show p ≤ 2*p*(1-p) by nlinarith)]
      nlinarith [sq_nonneg (p-1/4)]
    · have hn := mul_nonneg h0 (show 0 ≤ 2*p-1 by linarith)
      have hm := mul_nonneg (show 0 ≤ 1-p by linarith) (show 0 ≤ 2*p+1 by linarith)
      rw [max_eq_left (show 2*p*(1-p) ≤ p by nlinarith)]
      nlinarith
  · intro q _
    by_cases hq : q ≤ 1/9
    · refine ⟨1/4, ⟨by norm_num, by norm_num⟩, ?_⟩
      norm_num [regret2,v2,w2,max_def]
      linarith
    · refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
      norm_num [regret2,v2,w2,max_def]
      linarith

def A (p : ℝ) := p*(1-3*p+p^2)
def B (p : ℝ) := p*(1-p)*(1-2*p)
def D (p : ℝ) := p^2*(1-2*p)
def v3 (p : ℝ) := max p (max (2*p*(1-p)) (3*p*(1-p)^2))
def w3 (a b d p : ℝ) := p+a*A p+b*B p+d*D p
def regret3 (a b d p : ℝ) := v3 p-w3 a b d p
def H : ℝ := (3 + Real.sqrt 3)/6
def k : ℝ := 1/(6*Real.sqrt 3)
def ratio (p : ℝ) := (v3 p - p)/(B p+k)

lemma sqrt_sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
lemma sqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

lemma H_range : 3/4 < H ∧ H < 1 := by
  unfold H
  constructor <;> nlinarith [sqrt_sq, sqrt_pos]

lemma k_gt : 3/32 < k := by
  unfold k
  apply (lt_div_iff₀ (by positivity)).2
  nlinarith [sqrt_sq, sqrt_pos]

lemma B_fact (p : ℝ) : B p + k = (p-H)^2*(2*p+4*H-3) := by
  have hn : Real.sqrt 3 ≠ 0 := ne_of_gt sqrt_pos
  have hk : k = Real.sqrt 3/18 := by
    unfold k
    field_simp
    nlinarith [sqrt_sq]
  rw [hk]
  unfold B H
  nlinarith [sqrt_sq, congrArg (fun x : ℝ => x * p) sqrt_sq,
    congrArg (fun x : ℝ => x * Real.sqrt 3) sqrt_sq]

lemma B_high (p : ℝ) (hp : 1/2 ≤ p) : -k ≤ B p := by
  have h := mul_nonneg (sq_nonneg (p-H)) (show 0 ≤ 2*p+4*H-3 by linarith [H_range.1])
  linarith [B_fact p]

lemma B_at_H : B H = -k := by
  have h := B_fact H
  simp at h
  linarith

lemma v3_low (p : ℝ) (hp : 0 ≤ p) (h : p ≤ 1/3) : v3 p = 3*p*(1-p)^2 := by
  have h32 := mul_nonneg (mul_nonneg hp (show 0 ≤ 1-p by linarith))
    (show 0 ≤ 1-3*p by linarith)
  have h21 := mul_nonneg hp (show 0 ≤ 1-2*p by linarith)
  unfold v3
  rw [max_eq_right (show 2*p*(1-p) ≤ 3*p*(1-p)^2 by nlinarith)]
  exact max_eq_right (by nlinarith)

lemma v3_mid (p : ℝ) (h₁ : 1/3 ≤ p) (h₂ : p ≤ 1/2) : v3 p = 2*p*(1-p) := by
  have hp : 0 ≤ p := by linarith
  have h23 := mul_nonneg (mul_nonneg hp (show 0 ≤ 1-p by linarith))
    (show 0 ≤ 3*p-1 by linarith)
  have h21 := mul_nonneg hp (show 0 ≤ 1-2*p by linarith)
  unfold v3
  rw [max_eq_left (show 3*p*(1-p)^2 ≤ 2*p*(1-p) by nlinarith)]
  exact max_eq_right (by nlinarith)

lemma v3_high (p : ℝ) (h₁ : 1/2 ≤ p) (h₂ : p ≤ 1) : v3 p = p := by
  have hp : 0 ≤ p := by linarith
  have h23 := mul_nonneg (mul_nonneg hp (show 0 ≤ 1-p by linarith))
    (show 0 ≤ 3*p-1 by linarith)
  have h12 := mul_nonneg hp (show 0 ≤ 2*p-1 by linarith)
  unfold v3
  rw [max_eq_left (show 3*p*(1-p)^2 ≤ 2*p*(1-p) by nlinarith)]
  exact max_eq_left (by nlinarith)

theorem oracle3 (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    p*max ((1-p)^2) (v2 p) + (1-p)*v2 p = v3 p := by
  by_cases hl : p ≤ 1/3
  · have hn := mul_nonneg h0 (show 0 ≤ 1-2*p by linarith)
    have hm := mul_nonneg (show 0 ≤ 1-p by linarith) (show 0 ≤ 1-3*p by linarith)
    rw [v3_low p h0 hl, v2, max_eq_right (show p ≤ 2*p*(1-p) by nlinarith)]
    rw [max_eq_left (show 2*p*(1-p) ≤ (1-p)^2 by nlinarith)]
    ring
  · by_cases hm : p ≤ 1/2
    · have hn := mul_nonneg h0 (show 0 ≤ 1-2*p by linarith)
      have hp := mul_nonneg (show 0 ≤ 1-p by linarith) (show 0 ≤ 3*p-1 by linarith)
      rw [v3_mid p (by linarith) hm, v2, max_eq_right (show p ≤ 2*p*(1-p) by nlinarith)]
      rw [max_eq_right (show (1-p)^2 ≤ 2*p*(1-p) by nlinarith)]
      ring
    · have hn := mul_nonneg h0 (show 0 ≤ 2*p-1 by linarith)
      have hp := mul_nonneg (show 0 ≤ 1-p by linarith) (show 0 ≤ p by linarith)
      rw [v3_high p (by linarith) h1, v2, max_eq_left (show 2*p*(1-p) ≤ p by nlinarith)]
      rw [max_eq_right (show (1-p)^2 ≤ p by nlinarith)]
      ring

lemma B_pos (p : ℝ) (h0 : 0 < p) (h1 : p < 1/2) : 0 < B p := by
  unfold B
  exact mul_pos (mul_pos h0 (by linarith)) (by linarith)

lemma denom_pos (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) : 0 < B p+k := by
  have hb : 0 ≤ B p := by
    unfold B
    exact mul_nonneg (mul_nonneg h0 (by linarith)) (by linarith)
  linarith [k_gt]

lemma ratio_lt_one (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) : ratio p < 1 := by
  unfold ratio
  apply (div_lt_iff₀ (denom_pos p h0 h1)).2
  by_cases hp : p ≤ 1/3
  · rw [v3_low p h0 hp]
    unfold B
    nlinarith [sq_nonneg (p-3/16),
      mul_nonneg (sq_nonneg p) (show 0 ≤ 1/3-p by linarith), k_gt]
  · rw [v3_mid p (by linarith) h1]
    unfold B
    have hh := mul_nonneg (sq_nonneg p) (show 0 ≤ 2*p-2/3 by linarith)
    have hh₂ := mul_nonneg (show 0 ≤ 1/2-p by linarith) (show 0 ≤ 1/2+p by linarith)
    nlinarith [k_gt]

lemma exists_low_worst :
    ∃ l ∈ Ioo (0:ℝ) (1/2), 0 < ratio l ∧ ratio l < 1 ∧
      ∀ p ∈ Icc (0:ℝ) (1/2), ratio p ≤ ratio l := by
  have hcont : ContinuousOn ratio (Icc (0:ℝ) (1/2)) := by
    unfold ratio v3 B
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro p hp
      exact ne_of_gt (denom_pos p hp.1 hp.2)
  obtain ⟨l, hl, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) (1/2)).Nonempty from ⟨0, by constructor <;> norm_num⟩) hcont
  change ∀ ⦃p⦄, p ∈ Icc (0:ℝ) (1/2) → ratio p ≤ ratio l at hmax
  have hpos : 0 < ratio (1/4) := by
    unfold ratio
    apply div_pos _ (denom_pos _ (by norm_num) (by norm_num))
    rw [v3_low _ (by norm_num) (by norm_num)]
    norm_num
  have hposl := hpos.trans_le (hmax (p := 1/4) ⟨by norm_num,by norm_num⟩)
  have hzero : ratio 0 = 0 := by norm_num [ratio,v3,B,max_def]
  have hhalf : ratio (1/2) = 0 := by
    unfold ratio
    rw [v3_mid _ (by norm_num) (by norm_num)]
    norm_num
  refine ⟨l, ⟨?_, ?_⟩, hposl, ratio_lt_one l hl.1 hl.2, fun p hp => hmax hp⟩
  · exact lt_of_le_of_ne hl.1 (by intro e; rw [← e, hzero] at hposl; linarith)
  · exact lt_of_le_of_ne hl.2 (by intro e; rw [e, hhalf] at hposl; linarith)

theorem horizonThree :
    ∃ l ∈ Ioo (0:ℝ) (1/2), 0 < ratio l ∧ ratio l < 1 ∧
      (∀ p ∈ Icc (0:ℝ) (1/2), ratio p ≤ ratio l) ∧
      (∀ p ∈ Icc (0:ℝ) 1, regret3 0 (ratio l) 0 p ≤ k * ratio l) ∧
      (∀ a b d : ℝ, 0 ≤ a → 0 ≤ d →
        ∃ p ∈ Icc (0:ℝ) 1, k * ratio l ≤ regret3 a b d p) := by
  obtain ⟨l,hl,hbpos,hblt,hmax⟩ := exists_low_worst
  have hk : 0 < k := by linarith [k_gt]
  have hbL := B_pos l hl.1 hl.2
  have hHlow : 1/2 ≤ H := by linarith [H_range.1]
  have hH := H_range.2
  have hV_H := v3_high H hHlow hH.le
  have hV_l : v3 l - l = ratio l * (B l+k) := by
    conv_rhs => unfold ratio
    rw [div_mul_cancel₀ _ (ne_of_gt (denom_pos l hl.1.le hl.2.le))]
  refine ⟨l,hl,hbpos,hblt,hmax,?_,?_⟩
  · intro p hp
    rcases le_total p (1/2) with h|h
    · have hr := hmax p ⟨hp.1,h⟩
      unfold ratio at hr ⊢
      have hh := (div_le_iff₀ (denom_pos p hp.1 h)).1 hr
      unfold regret3 w3
      linarith
    · have hh := mul_le_mul_of_nonneg_left (B_high p h) hbpos.le
      unfold regret3 w3
      rw [v3_high p h hp.2]
      nlinarith
  · intro a b d ha hd
    have hAl : A l = B l-l^3 := by unfold A B; ring
    have hAH : A H = B H-H^3 := by unfold A B; ring
    have hnonA : k*A l+B l*A H ≤ 0 := by
      rw [hAl,hAH,B_at_H]
      have hh1 := mul_nonneg hk.le (pow_nonneg hl.1.le 3)
      have hh2 := mul_nonneg hbL.le (pow_nonneg (by linarith : 0 ≤ H) 3)
      nlinarith
    have hnonD : k*D l+B l*D H ≤ 0 := by
      have leH : l ≤ H := by linarith [hl.2,H_range.1]
      have hl0 : 0 < 1-l := by linarith [hl.2]
      have hH0 : 0 < 1-H := by linarith
      have hrel (p : ℝ) (hp : p < 1) : D p = B p*(p/(1-p)) := by
        unfold B D
        field_simp [show 1-p ≠ 0 by linarith]
        ring
      rw [hrel l (by linarith [hl.2]), hrel H hH, B_at_H]
      have hrat : l/(1-l) ≤ H/(1-H) := by
        apply (div_le_div_iff₀ hl0 hH0).2
        nlinarith
      have hh := mul_le_mul_of_nonneg_left hrat (mul_nonneg hk.le hbL.le)
      nlinarith
    have hweighted :
        (k+B l)*(k*ratio l) ≤ k*regret3 a b d l + B l*regret3 a b d H := by
      unfold regret3 w3
      have h1 := mul_nonpos_of_nonneg_of_nonpos ha hnonA
      have h2 := mul_nonpos_of_nonneg_of_nonpos hd hnonD
      rw [hV_H,B_at_H]
      nlinarith only [h1,h2, congrArg (fun x : ℝ => k*x) hV_l]
    by_cases hc : k*ratio l ≤ regret3 a b d l
    · exact ⟨l, ⟨hl.1.le, by linarith [hl.2]⟩, hc⟩
    · refine ⟨H,⟨by linarith,hH.le⟩, ?_⟩
      by_cases hf : k*ratio l ≤ regret3 a b d H
      · exact hf
      · have ht := mul_lt_mul_of_pos_left (lt_of_not_ge hc) hk
        have hs := mul_lt_mul_of_pos_left (lt_of_not_ge hf) hbL
        linarith

/-- Expansion of the two disjoint winning branches. -/
theorem two_history_value (q p : ℝ) :
    p*q*(1-p)+(1-p*q)*p = w2 q p := by
  unfold w2
  ring

/-- Expansion of the three disjoint winning branches. -/
theorem three_history_value (a b d p : ℝ) :
    a*p*(1-p)^2+(b*(1-p)*p+d*p^2)*(1-p)+
      (1-a*p-b*(1-p)*p-d*p^2)*p = w3 a b d p := by
  unfold w3 A B D
  ring

theorem upper_bound_open_iff_closed
    (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) :
    (∀ p ∈ Ioo (0:ℝ) 1, f p ≤ r) ↔ (∀ p ∈ Icc (0:ℝ) 1, f p ≤ r) := by
  constructor
  · intro ho p hp
    have hc : IsClosed (f ⁻¹' Iic r) := isClosed_Iic.preimage hf
    have hs : Ioo (0:ℝ) 1 ⊆ f ⁻¹' Iic r := fun _ hx => ho _ hx
    have h := hc.closure_subset_iff.mpr hs
    rw [closure_Ioo (show (0:ℝ) ≠ 1 by norm_num)] at h
    exact h hp
  · intro hc p hp
    exact hc p ⟨hp.1.le,hp.2.le⟩

theorem horizonTwo_open :
    (∀ p ∈ Ioo (0:ℝ) 1, regret2 (1/9) p ≤ 1/9) ∧
    (∀ q ∈ Icc (0:ℝ) 1, ∀ r : ℝ,
      (∀ p ∈ Ioo (0:ℝ) 1, regret2 q p ≤ r) → 1/9 ≤ r) := by
  refine ⟨fun p hp => horizonTwo.1 p ⟨hp.1.le,hp.2.le⟩, ?_⟩
  intro q hq r hr
  have hc : Continuous (regret2 q) := by unfold regret2 v2 w2; fun_prop
  obtain ⟨p,hp,hl⟩ := horizonTwo.2 q hq
  exact hl.trans ((upper_bound_open_iff_closed _ hc r).1 hr p hp)

#print axioms horizonTwo_open
#print axioms three_history_value

#print axioms oracle2
#print axioms horizonTwo
#print axioms oracle3
#print axioms horizonThree
end
end LastSuccess
