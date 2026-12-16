import FluxSlit
import Sections

open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}


lemma off_seam (hb : Balanced q r) {u : ℝ → ℝ} (hu : Continuous u) :
    ∀ᵐ z : ℂ, 0 < green q r z → green q r z ≠ u z.re := by
  let H := fun x => exp ((q.natDegree:ℝ)*u x + log (r^q.natDegree))
  have hm : ∀ᵐ w : ℝ × ℝ, sample q w.1 w.2 ≠ H w.1 := by
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · apply MeasurableSet.compl
      have hs : Continuous (fun w : ℝ × ℝ => sample q w.1 w.2) :=
        (q.continuous.comp (by unfold xy; fun_prop)).norm
      have hH : Continuous H := by unfold H; fun_prop
      exact measurableSet_eq_fun hs.measurable (hH.comp continuous_fst).measurable
    · filter_upwards with x
      rw [ae_iff]
      simpa only [ne_eq,not_not] using (sample_finite hb.degree x (H x)).measure_zero volume
  filter_upwards [Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae hm] with z hz
  intro hg he
  simp only [Complex.measurableEquivRealProd_apply, sample, to_plane, H, ← he] at hz
  have hn : (q.natDegree:ℝ) ≠ 0 := by exact_mod_cast hb.degree
  have ht : r^q.natDegree < ‖q.eval z‖ := lt_of_not_ge (fun h => hg.ne' (green_zero h))
  apply hz
  rw [green, max_eq_right ht.le, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, sub_add_cancel,
    exp_log ((pow_pos hb.radius _).trans ht)]

lemma lower_geometry {C g : ℝ} (hC : 0 < C) (hR : 2*C+1 ≤ ‖z‖) (h1 : 3 ≤ g)
    (h2 : |g - logN z| * ‖z‖^2 ≤ C) (h3 : g < b z.re) :
    3 < |z.re| ∧ ‖z‖ ≤ 2*|z.re| ∧ z.im^2 ≤ 2*C ∧ |z.im| ≤ C+1 ∧
    |g-b z.re| * ‖z‖^2 ≤ C := by
  have hz : 1 ≤ ‖z‖ := by linarith
  have hx := b_small (show 0 < b z.re by linarith)
  have hx' : 3 < |z.re| := by linarith [Real.add_one_le_exp (b z.re)]
  have hp := (exp_pos (b z.re)).trans_le hx
  have hl := (le_log_iff_exp_le hp).mpr hx
  have hr := Complex.abs_re_le_norm z
  have hk := log_le_log hp hr
  have ha : (log ‖z‖ - g) * ‖z‖^2 ≤ C := by
    rw [show log ‖z‖ - g = -(g - logN z) by unfold logN; ring]
    exact (mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg _)).trans h2
  have he : (‖z‖-|z.re|)*‖z‖ ≤ C := by
    have ht := (le_div_iff₀ (zero_lt_one.trans_le hz)).mp
      (log_tangent hp (zero_lt_one.trans_le hz))
    linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg z),
      mul_le_mul_of_nonneg_right (h3.le.trans hl) (sq_nonneg ‖z‖)]
  have hi : z.im^2 ≤ 2*C := by
    have hs : ‖z‖^2 = |z.re|^2 + z.im^2 := by rw [sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [sq_nonneg (‖z‖-|z.re|)]
  refine ⟨hx', ?_, hi, ?_, ?_⟩
  · linarith [le_mul_of_one_le_right (sub_nonneg.mpr hr) hz]
  · nlinarith [sq_nonneg (|z.im|-1), sq_abs z.im]
  · rw [abs_of_neg (sub_neg.mpr h3)]
    exact (mul_le_mul_of_nonneg_right (by linarith : -(g-b z.re) ≤ log ‖z‖ - g)
      (sq_nonneg _)).trans ha

def axis (p : ℝ) : ℂ → ℝ := refC p ∘ pr

lemma b_axis (z : ℂ) : b z.re = axis 2 z := by
  rw [axis, Function.comp_apply, ref_two, b, G, xy_zero, pr_apply]

lemma u_axis (hp : -2 < p) (z : ℂ) : U p z.re 0 = axis p z := by
  rw [U_is_slit hp, xy_zero]; rfl

lemma axis_decay {C D : ℝ} (h : 3 < |z.re|) (hR : ‖z‖ ≤ 2*|z.re|)
    (hi : z.im^2 ≤ 2*C) (hi' : |z.im| ≤ C+1)
    (hd : DifferentiableAt ℝ (refC p) (pr z))
    (hf : ‖fderiv ℝ (refC p) (pr z) - fderiv ℝ logN (pr z)‖ * ‖pr z‖^2 ≤ D)
    {e : ℂ} (he : ‖e‖ ≤ 1) :
    |ed e (axis p) z - ed e logN z| * ‖z‖^2 ≤ 4*D + 3*C + 1 := by
  have hh := pr_log (by linarith : 1 ≤ |z.re|) he
  have hp : ‖pr e‖ ≤ 1 := by rw [pr_norm]; exact (Complex.abs_re_le_norm e).trans he
  have ha : ed e (axis p) z = ed (pr e) (refC p) (pr z) := by
    rw [ed, axis, fderiv_comp _ hd pr.differentiableAt,pr.hasFDerivAt.fderiv]; rfl
  have ht := dir_bound hf hp
  have hsq : ‖z‖^2 ≤ 4*‖pr z‖^2 := by
    rw [pr_norm]
    nlinarith [pow_le_pow_left₀ (norm_nonneg z) hR 2]
  rw [ha]
  have hu := abs_sub_le (ed (pr e) (refC p) (pr z)) (ed (pr e) logN (pr z)) (ed e logN z)
  have hv := mul_le_mul_of_nonneg_left hsq (abs_nonneg (ed (pr e) (refC p) (pr z) - ed (pr e) logN (pr z)))
  linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg ‖z‖)]

#print axioms off_seam
#print axioms axis_decay
end Flux
end Split509
