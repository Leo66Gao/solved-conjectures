import RegBound
import Quadratic
/-!
Sharp Green gradient estimate and O(1/r) bound on the actual quadratic
tensor at the pole. Only the open upper half-plane is needed for weak tests.
-/
open Set Real Filter Topology MeasureTheory Metric InnerProductSpace
open scoped ContDiff
noncomputable section
namespace Split509.Chart
open Weak
variable {p x s : ℝ} {z : ℂ}

lemma log_norm_bound (hz : z ≠ 0) :
    ‖fderiv ℝ (fun w : ℂ => log ‖w‖) z‖ = ‖z‖⁻¹ := by
  have hp := norm_pos_iff.mpr hz
  have h : HasGradientAt (fun w : ℂ => log ‖w‖) ((‖z‖^2)⁻¹ • z) z := by
    simpa only [sub_zero] using grad_log_rad (z:=z) 0 (by simpa using hp)
  rw [h.hasFDerivAt.fderiv,LinearIsometryEquiv.norm_map,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp

lemma slit_branch (hz : z ∉ slit) :
    ∃ W : ℂ → ℂ, AnalyticAt ℂ W z ∧ W z ≠ 0 ∧
      ∀ᶠ u in 𝓝 z, u * W u = W u^2 + 1 ∧ slitGreen u = log ‖W u‖ := by
  obtain ⟨d,hd,hw⟩ := outside_branch hz
  have hne : z^2-4 ≠ 0 := by
    intro he
    have hd0 : d = 0 := by apply sq_eq_zero_iff.mp; rw [hd,he]
    rw [hd0,add_zero,norm_div] at hw
    have he' : ‖z‖^2 = 4 := by rw [← norm_pow,sub_eq_zero.mp he]; norm_num
    norm_num at hw
    nlinarith
  let R := fun u : ℂ => (u^2-4)/(z^2-4)
  have he : R z = 1 := div_self hne
  have ha : AnalyticAt ℂ R z := by unfold R; fun_prop
  have hl := ha.clog (he.symm ▸ Complex.one_mem_slitPlane)
  let D := fun u => d * Complex.exp (Complex.log (R u) / 2)
  let W := fun u : ℂ => (u + D u)/2
  have hD : AnalyticAt ℂ D z := analyticAt_const.mul (hl.div_const.cexp)
  have hW : AnalyticAt ℂ W z := (analyticAt_id.add hD).div_const
  have h0 : 1 < ‖W z‖ := by simpa [W,D,he] using hw
  refine ⟨W,hW,norm_pos_iff.mp (by linarith),?_⟩
  filter_upwards [hW.continuousAt.norm.eventually (lt_mem_nhds h0),
    ha.continuousAt.eventually_ne (show R z ≠ 0 by rw [he]; norm_num)] with u hu hur
  have hsq : D u ^ 2 = u^2-4 := by
    unfold D
    rw [mul_pow,hd,pow_two (Complex.exp _),← Complex.exp_add,add_halves,Complex.exp_log hur]
    unfold R
    field_simp
  have h : u * W u = W u^2 + 1 := by unfold W;linear_combination -hsq / 4
  exact ⟨h,slit_formula hu.le h⟩

theorem slit_deriv_bound (hz : z ∉ slit) :
    ‖fderiv ℝ slitGreen z‖ ^ 2 * (‖z+2‖ * ‖z-2‖) ≤ 1 := by
  obtain ⟨W,hW,h0,he⟩ := slit_branch hz
  have hh : (fun t => t * W t) =ᶠ[𝓝 z] fun t => W t^2+1 := he.mono (fun _ hu => hu.1)
  have hl : slitGreen =ᶠ[𝓝 z] (fun w : ℂ => log ‖w‖) ∘ W := he.mono (fun _ hu => hu.2)
  have hd := hW.differentiableAt
  have hd' := ((hasDerivAt_id' z).fun_mul hd.hasDerivAt).unique
    (((hd.hasDerivAt.pow 2).add_const 1).congr_of_eventuallyEq hh)
  norm_num at hd'
  have hu : (2 * W z - z) * deriv W z = W z := by linear_combination -hd'
  have hv : (2 * W z - z) ^ 2 = (z + 2)*(z - 2) := by
    linear_combination -4 * hh.eq_of_nhds
  have he' : (‖z+2‖ * ‖z-2‖) * ‖deriv W z‖^2 = ‖W z‖^2 := by
    rw [← norm_mul,← hv, norm_pow, ← mul_pow,← norm_mul,hu]
  have hg : DifferentiableAt ℝ (fun w : ℂ => log ‖w‖) (W z) :=
    (differentiableAt_id.norm ℂ h0).log (norm_ne_zero_iff.mpr h0)
  rw [hl.fderiv_eq, fderiv_comp _ hg (hd.restrictScalars ℝ)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_comp_le _ _) 2) (by positivity))
  rw [log_norm_bound h0,hd.fderiv_restrictScalars ℝ,ContinuousLinearMap.norm_restrictScalars,
    ← norm_deriv_eq_norm_fderiv,mul_pow, mul_assoc, mul_comm (‖deriv W z‖^2),he',
    inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr h0))]

def poleMap (p : ℝ) (u : ℝ × ℝ) :=
  conformal (ratio p)⁻¹ (midpoint p)
    (xy u.1 (√(4 * cosh u.2^2-u.1^2) * tanh u.2))

lemma poleMap_form (p x s : ℝ) (hs : 0 ≤ s) :
    poleMap p (x,s) = (xy x (height x s) - (midpoint p:ℂ)) / (ratio p : ℂ) := by
  have ht : 0 ≤ tanh s := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr hs) (cosh_pos _).le
  simp only [poleMap,conformal,Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul,
    height, Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq ht]

lemma poleMap_at (hp : -2 < p) : poleMap p (p,0) = 2 := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  have ha' : (ratio p : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [poleMap_form _ _ _ le_rfl,height,tanh_zero]
  simp only [OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,zero_pow,mul_zero,
    Real.sqrt_zero,xy_zero,div_eq_iff ha']
  unfold midpoint ratio;push_cast;ring

lemma poleMap_smooth (hp : -2 < p) (hp' : p < 2) :
    ContDiffAt ℝ ⊤ (poleMap p) (p,0) := by
  have he : 0 < 4 * cosh 0 ^ 2 - p^2 := by rw [cosh_zero];nlinarith
  have ht : ContDiffAt ℝ ⊤ (fun u : ℝ × ℝ =>
      √(4 * cosh u.2^2-u.1^2) * tanh u.2) (p,0) := by
    simp only [tanh_eq_sinh_div_cosh]
    fun_prop (disch := first | exact he.ne' | exact (cosh_pos _).ne')
  have hx : ContDiffAt ℝ ⊤ (fun u : ℝ × ℝ => (u.1:ℂ)) (p,0) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst
  have hy : ContDiffAt ℝ ⊤ (fun u : ℝ × ℝ =>
      ((√(4 * cosh u.2^2-u.1^2) * tanh u.2 : ℝ):ℂ)) (p,0) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ ht
  exact ((hx.add (hy.mul contDiffAt_const)).sub contDiffAt_const).const_smul _

lemma poleMap_high (hp : -2 < p) (hp' : p < 2) (hb : b x < s) :
    high p =ᶠ[𝓝 (x,s)] slitGreen ∘ poleMap p := by
  filter_upwards [(b_continuous.comp continuous_fst).continuousAt.eventually_lt
      continuousAt_snd hb] with u hu
  have hs : 0 ≤ u.2 := (G_nonneg u.1 0).trans hu.le
  change b u.1 < u.2 at hu
  rw [← Prod.eta u,← F_high hp hp' hu.le,F,if_pos hu.le,U_is_slit hp,
    Function.comp_apply,poleMap_form _ _ _ hs]

lemma poleMap_out (hp : -2 < p) (hp' : p < 2) (hb : b x < s) :
    poleMap p (x,s) ∉ slit := by
  have hs : 0 < s := (G_nonneg x 0).trans_lt hb
  intro h
  have hzero := (slit_zero _).mpr h
  change (slitGreen ∘ poleMap p) (x,s) = 0 at hzero
  rw [← (poleMap_high hp hp' hb).eq_of_nhds,← F_high hp hp' hb.le,F_axis hb.le] at hzero
  exact (arcosh_pos (axisP_large hp hp' hb.le (.inr hs.ne'))).ne' hzero

lemma poleMap_dist (hp : -2 < p) (hp' : p < 2) {k : ℝ}
    (hk : 0 < k) (hk' : k ≤ 1) (hx : x^2+k^2 ≤ 4) (hb : b x ≤ s) :
    k * ‖(x,s)-(p,0)‖ ≤ ‖poleMap p (x,s)-2‖ := by
  have hs : 0 ≤ s := (G_nonneg x 0).trans hb
  have h₁ := G_near (v := height x s) hx
  rw [G_height hb] at h₁
  have ha : 0 < ratio p := by unfold ratio;linarith
  have ha' : (ratio p : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have he : (midpoint p : ℂ)+2*(ratio p : ℂ) = p := by
    unfold midpoint ratio;push_cast;ring
  have h₂ : poleMap p (x,s)-2 = (xy x (height x s)-(p:ℂ))/(ratio p:ℂ) := by
    rw [poleMap_form _ _ _ hs]
    conv_rhs => rw [← he]
    field_simp;ring
  rw [h₂,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  suffices hh : k * ‖(x,s)-(p,0)‖ ≤ ‖xy x (height x s)-(p:ℂ)‖ from
    (le_div_iff₀ ha).mpr ((mul_le_of_le_one_right (by positivity)
      (by unfold ratio;linarith)).trans hh)
  rw [Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub,sub_zero, Real.norm_eq_abs,abs_of_nonneg hs]
  rw [mul_max_of_nonneg _ _ hk.le,max_le_iff]
  constructor
  · have h := Complex.abs_re_le_norm (xy x (height x s)-(p:ℂ))
    rw [Complex.sub_re,xy_re,Complex.ofReal_re] at h
    exact (mul_le_of_le_one_left (abs_nonneg _) hk').trans h
  · have h := Complex.abs_im_le_norm (xy x (height x s)-(p:ℂ))
    rw [Complex.sub_im,xy_im,Complex.ofReal_im,sub_zero] at h
    rw [mul_comm];exact h₁.trans h

lemma poleMap_bound (hp : -2 < p) (hp' : p < 2) {k D : ℝ} (hk : 0 < k)
    (hk' : k ≤ 1) (hx : x^2+k^2 ≤ 4) (hb : b x < s)
    (h₁ : 1 ≤ ‖poleMap p (x,s)+2‖)
    (h₂ : DifferentiableAt ℝ (poleMap p) (x,s))
    (h₃ : ‖fderiv ℝ (poleMap p) (x,s)‖ ≤ D) :
    ‖fderiv ℝ (high p) (x,s)‖ ^ 2 ≤ D^2 / (k * ‖(x,s)-(p,0)‖) := by
  have hs : 0 < s := (G_nonneg x 0).trans_lt hb
  have hn : 0 < ‖(x,s)-(p,0)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by simp [hs.ne']))
  have hw := poleMap_out hp hp' hb
  have h₄ := (slit_harmonic hw).1.differentiableAt (by norm_num)
  rw [(poleMap_high hp hp' hb).fderiv_eq, fderiv_comp _ h₄ h₂]
  let w := poleMap p (x,s)
  have he : ‖fderiv ℝ slitGreen w‖^2 * (k * ‖(x,s)-(p,0)‖) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (slit_deriv_bound hw)
    exact (poleMap_dist hp hp' hk hk' hx hb.le).trans (le_mul_of_one_le_left (norm_nonneg _) h₁)
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _))) 2)
  rw [mul_pow,le_div_iff₀ (by positivity),mul_right_comm]
  exact mul_le_of_le_one_left (sq_nonneg _) he

theorem coeff_pole (hp : -2 < p) (hp' : p < 2) :
    ∃ C > (0:ℝ), ∀ᶠ z : ℝ × ℝ in 𝓝 (p,0), 0 < z.2 →
      |A p z| ≤ C/‖z-(p,0)‖ ∧ |L p z| ≤ C/‖z-(p,0)‖ ∧ |M p z| ≤ C/‖z-(p,0)‖ := by
  let k := min 1 (√(4-p^2)/2)
  have hh : 0 < 4-p^2 := by nlinarith
  have hk : 0 < k := lt_min (by norm_num) (by positivity)
  have hk' : k ≤ 1 := min_le_left _ _
  have hx : p^2+k^2 < 4 := by
    have hu := min_le_right 1 (√(4-p^2)/2)
    change k ≤ _ at hu
    nlinarith [sq_sqrt hh.le]
  have h := poleMap_smooth hp hp'
  let D := ‖fderiv ℝ (poleMap p) (p,0)‖ + 1
  have hd : 0 < D := by unfold D;positivity
  have hh₁ : ∀ᶠ z in 𝓝 (p,(0:ℝ)), 1 < ‖poleMap p z + 2‖ :=
    (h.continuousAt.add continuousAt_const).norm.eventually
      (lt_mem_nhds (show 1 < ‖poleMap p (p,0) + 2‖ by rw [poleMap_at hp];norm_num))
  have hh₂ : ∀ᶠ z : ℝ × ℝ in 𝓝 (p,0), z.1^2+k^2 < 4 :=
    (show ContinuousAt (fun z : ℝ × ℝ => z.1^2+k^2) (p,0) by fun_prop).eventually
      (gt_mem_nhds hx)
  have hh₃ : ∀ᶠ z : ℝ × ℝ in 𝓝 (p,0), ‖fderiv ℝ (poleMap p) z‖ < D :=
    (h.continuousAt_fderiv (by simp)).norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨(2*D^2)/k,by positivity,?_⟩
  filter_upwards [hh₁,hh₂,hh₃,h.eventually (by simp)] with z h₁ h₂ h₃ h₄ hs
  have h₅ : |z.1| ≤ 2 := by rw [abs_le];constructor <;> nlinarith [sq_nonneg k]
  have hb : b z.1 < z.2 := lt_of_eq_of_lt ((slit_zero _).mpr (by simp [slit,h₅])) hs
  have ht := poleMap_bound hp hp' hk hk' h₂.le hb h₁.le
    (h₄.differentiableAt (by simp)) h₃.le
  rw [show 2*D^2/k/‖z-(p,0)‖ = 2*(D^2/(k * ‖z-(p,0)‖)) by ring]
  apply tensor_norm
  rw [branch,if_pos hb.le]
  exact ht

#print axioms slit_deriv_bound
#print axioms coeff_pole
end Split509.Chart
