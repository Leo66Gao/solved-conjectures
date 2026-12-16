import Bridge
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {o w z : ℂ} {r p s x d : ℝ}

def scaleOut (p : ℝ) (z : ℂ) : ℂ := (z - (midpoint p : ℂ))/(ratio p : ℂ)
def refC (p : ℝ) (z : ℂ) := slitGreen (scaleOut p z)
def jouk (p : ℝ) (w : ℂ) := (midpoint p : ℂ) + (ratio p : ℂ)*(w+w⁻¹)
def jac (a : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ
def dj (p : ℝ) (w : ℂ) := (ratio p : ℂ) * (1 + -1 / w^2)

lemma jac_det (a : ℂ) : (jac a).det = ‖a‖^2 := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI_repr,Complex.coe_basisOneI,
    jac,Complex.sq_norm,Complex.normSq_apply]

lemma jouk_deriv (p : ℝ) (hw : 1 < ‖w‖) : HasFDerivAt (jouk p) (jac (dj p w)) w := by
  have hn : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have he : HasDerivAt (jouk p) (dj p w) w :=
    (((hasDerivAt_id' w).add ((hasDerivAt_id' w).inv hn)).const_mul
      (ratio p : ℂ)).const_add (midpoint p : ℂ)
  exact he.hasFDerivAt.restrictScalars ℝ

lemma scale_jouk (hp : -2 < p) (w : ℂ) : scaleOut p (jouk p w) = w + w⁻¹ := by
  have ha : (ratio p : ℂ) ≠ 0 := by exact_mod_cast (show ratio p ≠ 0 by unfold ratio;linarith)
  rw [scaleOut,jouk,add_sub_cancel_left,mul_div_cancel_left₀ _ ha]

lemma jouk_inj (hp : -2 < p) : InjOn (jouk p) {w : ℂ | 1 < ‖w‖} := by
  intro u hu v hv he
  change 1 < ‖u‖ at hu
  change 1 < ‖v‖ at hv
  have h := congrArg (scaleOut p) he
  rw [scale_jouk hp,scale_jouk hp] at h
  have hu' := norm_pos_iff.mp (zero_lt_one.trans hu)
  have hv' := norm_pos_iff.mp (zero_lt_one.trans hv)
  have hne : u*v ≠ 1 := by
    intro hd
    have hg : 1 < ‖u*v‖ := by rw [norm_mul];exact one_lt_mul_of_lt_of_le hu hv.le
    rw [hd,norm_one] at hg
    exact lt_irrefl _ hg
  have h0 : (u-v)*(u*v-1)=0 := by
    field_simp at h
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hne))

lemma ref_jouk (hp : -2 < p) (hw : 1 < ‖w‖) :
    refC p (jouk p w) = log ‖w‖ := by
  have hw' := norm_pos_iff.mp (zero_lt_one.trans hw)
  rw [refC, scale_jouk hp]
  exact slit_formula hw.le (by rw [add_mul,inv_mul_cancel₀ hw',sq])

lemma ref_diff (hp : -2 < p) (hw : 1 < ‖w‖) :
    DifferentiableAt ℝ (refC p) (jouk p w) := by
  have h : scaleOut p (jouk p w) ∉ slit := by
    intro hm
    have ht : refC p (jouk p w) = 0 := (slit_zero _).mpr hm
    rw [ref_jouk hp hw] at ht
    exact (log_pos hw).ne' ht
  exact ((slit_harmonic h).1.differentiableAt (by norm_num)).comp _ (by unfold scaleOut;fun_prop)

theorem conformal_product (a b : ℂ) :
    (inner ℝ b a)^2 + (inner ℝ b (Complex.I*a))^2 = ‖a‖^2 * ‖b‖^2 := by
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring

lemma jac_energy {f : ℂ → ℂ} {g : ℂ → ℝ} {a : ℂ}
    (hf : HasFDerivAt f (jac a) w) (hg : DifferentiableAt ℝ g (f w)) :
    |(jac a).det| • (‖∇ g (f w)‖^2) = ‖∇ (g ∘ f) w‖^2 := by
  have h := (hg.hasFDerivAt.comp w hf).fderiv
  have ha (x : ℂ) : inner ℝ (∇ (g ∘ f) w) x = inner ℝ (∇ g (f w)) (x*a) := by
    rw [inner_gradient_left,inner_gradient_left,h];rfl
  have hx := conformal_product 1 (∇ (g ∘ f) w)
  rw [ha,ha,one_mul,mul_one,norm_one,one_pow,one_mul] at hx
  rw [smul_eq_mul,jac_det,abs_of_nonneg (sq_nonneg _),← hx,conformal_product]

theorem jouk_energy (hp : -2 < p) (hw : 1 < ‖w‖) :
    |(jac (dj p w)).det| • (‖∇ (refC p) (jouk p w)‖^2) = (‖w‖^2)⁻¹ := by
  have hw' := zero_lt_one.trans hw
  have h : HasGradientAt (refC p ∘ jouk p) ((‖w‖^2)⁻¹ • w) w := by
    have hg := grad_log_rad (z:=w) 0 (by simpa using hw')
    simp only [sub_zero] at hg
    apply hg.congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hw)] with u hu
    exact ref_jouk hp hu
  rw [jac_energy (jouk_deriv p hw) (ref_diff hp hw),h.gradient,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp

def preDisk (p R : ℝ) : Set ℂ := {w | 1 < ‖w‖ ∧ ‖jouk p w‖ < R}

lemma preDisk_meas (p R : ℝ) : MeasurableSet (preDisk p R) := by
  refine (measurableSet_lt measurable_const measurable_norm).inter ?_
  exact measurableSet_lt (show Measurable (fun w => ‖jouk p w‖) by unfold jouk; fun_prop)
    measurable_const

lemma im_ne_zero : ∀ᵐ z : ℂ, z.im ≠ 0 := by
  rw [ae_iff]
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((MeasurableSet.univ.prod (measurableSet_singleton (0:ℝ))).nullMeasurableSet)
  change volume _ = ((volume:Measure ℝ).prod volume) _ at h
  rw [Measure.prod_prod,measure_singleton,mul_zero] at h
  simpa only [ne_eq,not_not,preimage,Complex.measurableEquivRealProd_apply,
    mem_prod,mem_univ,true_and,mem_singleton_iff] using h

lemma preDisk_image (hp : -2 < p) (R : ℝ) :
    jouk p '' preDisk p R =ᵐ[volume] ball (0:ℂ) R := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  have ha' : (ratio p : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  filter_upwards [im_ne_zero] with z hz
  apply propext
  change z ∈ jouk p '' preDisk p R ↔ z ∈ ball (0:ℂ) R
  rw [mem_ball,dist_zero_right]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact hw.2
  intro h
  let t := scaleOut p z
  have hn : t ∉ slit := by
    intro ht
    have him : t.im = 0 := ht.1
    simp [t,scaleOut,Complex.div_ofReal_im,ha.ne',hz] at him
  obtain ⟨d,hd,hw⟩ := outside_branch hn
  let w := (t+d)/2
  have hw' : 1 < ‖w‖ := hw
  have hw0 := norm_pos_iff.mp (zero_lt_one.trans hw')
  have ht : w + w⁻¹ = t := by
    field_simp
    unfold w
    linear_combination hd/4
  have hj : jouk p w = z := by
    rw [jouk,ht]
    unfold t scaleOut
    rw [mul_div_cancel₀ _ ha', add_sub_cancel]
  exact ⟨w,⟨hw',by rwa [hj]⟩,hj⟩

lemma ref_energy (hp : -2 < p) (R : ℝ) :
    pairing (U p) (U p) R = ∫ w in preDisk p R, (‖w‖^2)⁻¹ := by
  have hu : planeOf (refC p) = U p := by ext x y;exact (U_is_slit hp x y).symm
  have hm : MeasurableSet (disk R) := by
    exact (isOpen_lt (show Continuous (fun z : ℝ × ℝ => ‖xy z.1 z.2‖) by
      unfold xy; fun_prop) continuous_const).measurableSet
  have h : pairing (U p) (U p) R = ∫ z in jouk p '' preDisk p R, ‖∇ (refC p) z‖^2 := by
    rw [← hu,pairing, setIntegral_congr_set (preDisk_image hp R),
      ← integral_indicator hm, ← integral_indicator measurableSet_ball]
    change (∫ p' : ℝ × ℝ, (disk R).indicator (dotGrad _ _) p') = _
    rw [← Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards [preDisk_image hp R] with z hz
    simp only [Complex.measurableEquivRealProd_apply,indicator,disk,mem_ofPred_eq,
      to_plane,mem_ball,dist_zero_right]
    split_ifs with h
    · have hmem : z ∈ jouk p '' preDisk p R := by
        exact Eq.mpr hz (show z ∈ ball (0 : ℂ) R by rwa [mem_ball,dist_zero_right])
      obtain ⟨w,hw,rfl⟩ := hmem
      exact pairing_grad (ref_diff hp hw.1)
    · rfl
  rw [h,integral_image_eq_integral_abs_det_fderiv_smul volume (preDisk_meas _ _)
    (f' := fun w => jac (dj p w)) (fun w hw => (jouk_deriv p hw.1).hasFDerivWithinAt)
    ((jouk_inj hp).mono (by intro w hw;exact hw.1))]
  exact setIntegral_congr_fun (preDisk_meas _ _) (fun w hw => jouk_energy hp hw.1)

#print axioms ref_energy
end Split509
