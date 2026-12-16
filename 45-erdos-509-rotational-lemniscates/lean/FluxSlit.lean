import GreenGrad
import RegTail
import RefEnergy
import WeakBalance
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}

def logN (z : ℂ) := log ‖z‖
def focal (p : ℝ) (u : ℂ) := (‖1-((-2:ℝ):ℂ)*u‖ + ‖1-(p:ℂ)*u‖) / (p+2)
def far (p : ℝ) (u : ℂ) := log (focal p u + √(focal p u ^ 2 - ‖u‖^2))

lemma focal_pos (hp : -2 < p) : 0 < focal p 0 := by
  simp only [focal, mul_zero, sub_zero, norm_one]
  exact div_pos (by norm_num) (by linarith)

lemma far_smooth (hp : -2 < p) : ContDiffAt ℝ 1 (far p) 0 := by
  have hc : ContDiffAt ℝ 1 (focal p) 0 := by
    unfold focal
    apply ContDiffAt.div_const
    apply ContDiffAt.add <;> apply ContDiffAt.norm ℂ <;> first | fun_prop | simp
  have hd : 0 < focal p 0 ^ 2 - ‖(0:ℂ)‖^2 := by
    simpa using pow_pos (focal_pos hp) 2
  exact (hc.add (((hc.pow 2).sub (contDiffAt_id.norm_sq ℝ)).sqrt hd.ne')).log
    (add_pos (focal_pos hp) (Real.sqrt_pos.mpr hd)).ne'

lemma ref_repr (hp : -2 < p) (hz : z ≠ 0) (hf : 0 < focal p z⁻¹) :
    refC p z = log ‖z‖ + far p z⁻¹ := by
  have h0 := norm_pos_iff.mpr hz
  have he (a : ℝ) : ‖z - a‖ = ‖z‖ * ‖1 - (a:ℂ)*z⁻¹‖ := by
    rw [← norm_mul, mul_sub, mul_one, mul_comm z ((a:ℂ)*z⁻¹), mul_assoc,
      inv_mul_cancel₀ hz, mul_one]
  have hu : U p z.re z.im = refC p z := by
    rw [U_is_slit hp, to_plane];rfl
  have hs : (‖z‖ * focal p z⁻¹)^2 - 1 = ‖z‖ ^2 * (focal p z⁻¹^2 - ‖z⁻¹‖^2) := by
    rw [norm_inv, mul_pow, mul_sub, inv_pow, mul_inv_cancel₀ (by positivity)]
  rw [← hu, U, to_plane, he, he, ← mul_add, mul_div_assoc, arcosh]
  change log (‖z‖ * focal p z⁻¹ + √((‖z‖ * focal p z⁻¹)^2 - 1)) = _
  rw [hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0.le, ← mul_add,
    Real.log_mul h0.ne' (by positivity)]
  rfl

lemma ref_decay (hp : -2 < p) : ∃ C > (0:ℝ), ∀ᶠ z : ℂ in cobounded ℂ,
    DifferentiableAt ℝ (refC p) z ∧ |refC p z - logN z| ≤ C ∧
    ‖fderiv ℝ (refC p) z - fderiv ℝ logN z‖ * ‖z‖^2 ≤ C := by
  have ht := tendsto_inv₀_cobounded (α:=ℂ)
  have hc : Continuous (focal p) := by unfold focal; fun_prop
  have he : ∀ᶠ z : ℂ in cobounded ℂ, refC p z = log ‖z‖ + far p z⁻¹ := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0),
      ht.eventually (hc.continuousAt.eventually (lt_mem_nhds (focal_pos hp)))] with z hz h
    exact ref_repr hp (norm_pos_iff.mp hz) h
  obtain ⟨C,hC,hgrad⟩ := grad_inverse_decay (far_smooth hp) he
  let D := |far p 0| + 1
  have hD : |far p 0| < D := lt_add_one _
  refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [he,hgrad, ht.eventually ((far_smooth hp).continuousAt.abs.eventually
    (gt_mem_nhds hD)), (tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop (E:=ℂ))).eventually
    (eventually_gt_atTop D)] with z he hg hD' hz
  have hm : |refC p z - logN z| ≤ D := by rw [he, logN, add_sub_cancel_left]; exact hD'.le
  have hpz : refC p z ≠ 0 := by
    change D < logN z at hz
    linarith [(abs_le.mp hm).1]
  exact ⟨(((slit_off.harmonic _ hpz).1.differentiableAt (by norm_num)).comp z
    (show DifferentiableAt ℝ (scaleOut p) z by unfold scaleOut; fun_prop)),
    hm.trans (le_max_right _ _),hg.trans (le_max_left _ _)⟩

lemma ref_two : refC 2 = slitGreen := by
  ext z
  norm_num [refC, scaleOut, midpoint, ratio]


variable {f : ℂ → ℝ} {e : ℂ} {C : ℝ}

lemma dir_bound (h : ‖fderiv ℝ f z - fderiv ℝ logN z‖ * ‖z‖^2 ≤ C) (he : ‖e‖ ≤ 1) :
    |ed e f z - ed e logN z| * ‖z‖^2 ≤ C := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) h
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ f z - fderiv ℝ logN z).le_opNorm e).trans
    (mul_le_of_le_one_right (norm_nonneg _) he)

lemma dir_log (hz : 0 < ‖z‖) (e : ℂ) :
    ed e logN z * ‖z‖^2 = z.re * e.re + z.im * e.im := by
  have hh : HasGradientAt logN ((‖z‖^2)⁻¹ • z) z := by
    unfold logN
    simpa only [sub_zero] using grad_log_rad (z:=z) 0 (by simpa using hz)
  rw [ed, ← inner_gradient_left, hh.gradient, real_inner_smul_left]
  simp
  field_simp

lemma dir_log_bd (hz : 0 < ‖z‖) (he : ‖e‖ ≤ 1) : |ed e logN z| * ‖z‖ ≤ 1 := by
  have hh : HasGradientAt logN ((‖z‖^2)⁻¹ • z) z := by
    unfold logN
    simpa only [sub_zero] using grad_log_rad (z:=z) 0 (by simpa using hz)
  rw [ed, ← inner_gradient_left, hh.gradient]
  refine (mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) he)) hz.le).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact le_of_eq (by field_simp)

def pr : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

@[simp] lemma pr_apply (z : ℂ) : pr z = (z.re:ℂ) := rfl
lemma pr_norm (z : ℂ) : ‖pr z‖ = |z.re| := by rw [pr_apply,Complex.norm_real,Real.norm_eq_abs]

lemma pr_log (h : 1 ≤ |z.re|) (he : ‖e‖ ≤ 1) :
    |ed (pr e) logN (pr z) - ed e logN z| * ‖z‖^2 ≤ z.im^2 + |z.im| := by
  have hz : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (h.trans (Complex.abs_re_le_norm _))
  have hz' : 0 < ‖pr z‖ := by rw [pr_norm]; linarith
  have hu := dir_log hz' (pr e)
  have he' := dir_log_bd hz' (e:=pr e) (by rw [pr_norm]; exact (Complex.abs_re_le_norm _).trans he)
  have hh := (le_mul_of_one_le_right (abs_nonneg _) (show 1 ≤ ‖pr z‖ by rwa [pr_norm])).trans he'
  have heq : ‖z‖^2 = ‖pr z‖^2 + z.im ^2 := by rw [pr_norm, sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
  rw [← abs_of_nonneg (sq_nonneg ‖z‖), ← abs_mul, sub_mul, dir_log hz, heq, mul_add, hu]
  simp only [pr_apply,Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, add_sub_add_left_eq_sub]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (sq_nonneg z.im)]
    exact mul_le_of_le_one_left (sq_nonneg _) hh
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_im_le_norm _).trans he)

#print axioms ref_decay
#print axioms pr_log
end Flux
end Split509
