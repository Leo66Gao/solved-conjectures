import RegMoving
open Set Real Filter Topology MeasureTheory Metric
open scoped ContDiff
noncomputable section
namespace Split509.Chart
open Weak
variable {p x s u : ℝ} {f g φ : Test} {z : ℝ × ℝ}

lemma dx_horizontal (hf : DifferentiableAt ℝ f (x,s)) :
    HasDerivAt (fun t => f (t,s)) (dx f (x,s)) x :=
  hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ s))

lemma dx_zero (hf : DifferentiableAt ℝ f (x,0))
    (he : ∀ᶠ t in 𝓝 x, f (t,0) = 0) : dx f (x,0) = 0 :=
  (dx_horizontal hf).unique ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq he)

lemma ds_even (hf : DifferentiableAt ℝ f (x,0))
    (he : ∀ t, f (x,-t) = f (x,t)) : ds f (x,0) = 0 := by
  have hd := ds_vertical hf
  have ht : HasDerivAt (fun t => f (x,t)) (ds f (x,0)) (-(0:ℝ)) := by rw [neg_zero];exact hd
  have h := ht.comp (h := fun t => -t) (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  have hh := hd.unique (h.congr_of_eventuallyEq (Eventually.of_forall fun t => (he t).symm))
  linarith

lemma speed_zero (x : ℝ) : speed (x,0) = 0 := by simp [speed]
lemma speed_dx_zero (x : ℝ) : dx speed (x,0) = 0 :=
  dx_zero ((speed_smooth _).differentiableAt (by simp)) (Eventually.of_forall speed_zero)

lemma bottom_zero (hf : ContDiffAt ℝ 3 f (x,0)) (hφ : ContDiffAt ℝ 2 φ (x,0))
    (he : ds φ (x,0) = 0)
    (hj : dx f (x,0) = 0 ∨ ds f (x,0) = 0 ∧ dx (ds f) (x,0) = 0) :
    fluxS f φ (x,0) = 0 := by
  rw [fluxS_formula hf hφ,speed_zero,speed_dx_zero,he]
  rcases hj with h|⟨h,h'⟩
  · rw [h];ring
  · rw [h,h'];ring

lemma pole_hi_even (hp : p < x) (t : ℝ) :
    high p (x,-t) = high p (x,t) := by
  simp [high,hp.not_gt,axisP,focus,distP,htSq,tanh_eq_sinh_div_cosh,neg_div]

lemma b_inner (hx : |x| < 2) : b x = 0 := (slit_zero _).mpr (by simp [slit,hx.le])

lemma bottom_high (hp : -2 < p) (hp' : p < 2) (hx : |x| < 2) (hn : x ≠ p)
    (hφ : ContDiffAt ℝ 2 φ (x,0)) (he : ds φ (x,0) = 0) :
    fluxS (high p) φ (x,0) = 0 := by
  have hf := high_smooth hp hp' (b_inner hx).le (.inl hn)
  apply bottom_zero (hf.of_le le_top) hφ he
  rcases lt_or_gt_of_ne hn with h|h
  · left
    apply dx_zero (hf.differentiableAt (by simp))
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx),gt_mem_nhds h]
      with t ht ht'
    rw [← F_high hp hp' (b_inner ht).le,transplant_zero hp ht'.le]
  · right
    refine ⟨ds_even (hf.differentiableAt (by simp)) (pole_hi_even h),?_⟩
    apply dx_zero ((ds_two (hf.of_le le_top)).differentiableAt (by norm_num))
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx),lt_mem_nhds h]
      with t ht ht'
    exact ds_even ((high_smooth hp hp' (b_inner ht).le (.inl ht'.ne')).differentiableAt
      (by simp)) (pole_hi_even ht')

lemma bottom_low (hp : -2 < p) (hp' : p < 2) (hx : 2 < |x|)
    (hφ : ContDiffAt ℝ 2 φ (x,0)) (he : ds φ (x,0) = 0) :
    fluxS (low p) φ (x,0) = 0 := by
  have hf := (low_smooth hp hp' hx.le 0).of_le
    (WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top))
  apply bottom_zero hf hφ he
  rcases lt_abs.mp hx with h|h
  · right
    have hu (t : ℝ) (ht : 2 < t) : ds (low p) (t,0) = 0 :=
      ds_even ((low_smooth hp hp' (ht.le.trans (le_abs_self _)) 0).differentiableAt
        (by simp)) (by simp [low,show ¬t<0 by linarith])
    refine ⟨hu x h,?_⟩
    apply dx_zero ((ds_two hf).differentiableAt (by norm_num))
    filter_upwards [lt_mem_nhds h] with t ht
    exact hu t ht
  · left
    apply dx_zero (hf.differentiableAt (by norm_num))
    filter_upwards [gt_mem_nhds (show x < 0 by linarith)] with t ht
    simp [low,ht]

#print axioms bottom_high
#print axioms bottom_low
end Split509.Chart
