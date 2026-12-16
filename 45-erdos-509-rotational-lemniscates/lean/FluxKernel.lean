import FluxUpper
import HDuality

open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}


variable {x x₁ x₂ s t : ℝ} {h : ℂ → ℝ}

def kernel (x t : ℝ) : ℝ := (|x|+1) / ((|x|+1)^2 + t^2)
def kernelMass := ∫ t : ℝ, (1+t^2)⁻¹

lemma kernel_eq (x : ℝ) : kernel x = fun t => (|x|+1)⁻¹ * (1+(t/(|x|+1))^2)⁻¹ := by
  ext t; unfold kernel
  have ha : 0 < |x|+1 := by positivity
  field_simp

lemma kernel_int (x : ℝ) : Integrable (kernel x) := by
  rw [kernel_eq]
  exact ((integrable_comp_div_iff (fun t : ℝ => (1+t^2)⁻¹)
    (show |x|+1 ≠ 0 by positivity)).mpr integrable_inv_one_add_sq).const_mul _

lemma kernel_integral (x : ℝ) : (∫ t, kernel x t) = kernelMass := by
  rw [kernel_eq,integral_const_mul,
    Measure.integral_comp_div (fun t : ℝ => (1+t^2)⁻¹),
    abs_of_pos (by positivity : 0 < |x|+1), smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
  rfl

lemma kernel_bound {C : ℝ} (hc : 0 < C) (hx : |x₁-x| ≤ 1) (hz : 1 ≤ ‖xy x₁ t‖)
    (hd : ‖fderiv ℝ h (xy x₁ t) - fderiv ℝ logN (xy x₁ t)‖ * ‖xy x₁ t‖^2 ≤ C) :
    |ed 1 h (xy x₁ t)| ≤ 10*(C+1) * kernel x t := by
  let R := ‖xy x₁ t‖
  have hr : 0 < R := zero_lt_one.trans_le hz
  have h1 := dir_bound hd (e:=1) (by simp)
  have he : ed 1 logN (xy x₁ t) * R^2 = x₁ := by simpa [R] using dir_log hr 1
  have hx' : |x₁| ≤ |x|+1 := by linarith [abs_sub_abs_le_abs_sub x₁ x]
  have hx'' : |x| ≤ |x₁|+1 := by
    rw [abs_sub_comm] at hx
    linarith [abs_sub_abs_le_abs_sub x x₁]
  have hx0 : |x₁| ≤ R := by simpa using Complex.abs_re_le_norm (xy x₁ t)
  have hk : (|x|+1)^2 + t^2 ≤ 10*R^2 := by
    have hu : |x| + 1 ≤ 3*R := by change 1 ≤ R at hz; linarith
    have ht : t^2 ≤ R^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg t) (by simpa using Complex.abs_im_le_norm (xy x₁ t)) 2
    nlinarith [pow_le_pow_left₀ (by positivity) hu 2]
  have hv : |ed 1 h (xy x₁ t)| * R^2 ≤ (C+1) * (|x|+1) := by
    rw [← abs_of_nonneg (sq_nonneg ‖xy x₁ t‖), ← abs_mul, sub_mul, he] at h1
    have hg := abs_sub_le (ed 1 h (xy x₁ t)*R^2) x₁ 0
    rw [sub_zero, sub_zero, abs_mul, abs_of_nonneg (sq_nonneg R)] at hg
    linarith [mul_nonneg hc.le (abs_nonneg x)]
  rw [kernel, ← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hk (abs_nonneg _)).trans (by linarith)

lemma xy_deriv (x t : ℝ) : HasDerivAt (fun w : ℝ => xy w t) 1 x := by
  have hx := Complex.ofRealCLM.hasFDerivAt (x:=x)
  simpa [xy] using (hx.hasDerivAt.add_const ((t:ℂ)*Complex.I))

lemma xy_near {w : ℝ} (hx : |x₁-x| ≤ 1) (hw : |w-x| ≤ 1) (t : ℝ) :
    ‖xy x₁ t‖ ≤ ‖xy w t‖ + 2 := by
  have ht := norm_le_norm_sub_add (xy x₁ t) (xy w t)
  have he : ‖xy x₁ t - xy w t‖ = |x₁-w| := by
    rw [xy,xy,add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs]
  rw [he] at ht
  rw [abs_sub_comm] at hw
  linarith [abs_sub_le x₁ x w]

lemma horizontal_one (hc : Continuous h) {C : ℝ} (hC : 0 < C)
    (he : ∀ᶠ z : ℂ in cobounded ℂ, DifferentiableAt ℝ h z ∧
      ‖fderiv ℝ h z - fderiv ℝ logN z‖ * ‖z‖^2 ≤ C) :
    ∃ S : ℝ, ∀ {s x x₁ x₂ : ℝ}, S ≤ s → |x₁-x| ≤ 1 → |x₂-x| ≤ 1 → ∀ t,
      |max (h (xy x₁ t)) s - max (h (xy x₂ t)) s| ≤
        10*(C+1) * kernel x t * |x₁-x₂| := by
  obtain ⟨T,hT⟩ := tail_norm (he.and (tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)))
  obtain ⟨S,hS⟩ := (isCompact_closedBall (0:ℂ) (T+2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨S,?_⟩
  intro s x x₁ x₂ hs h₁ h₂ t
  have hk : 0 ≤ kernel x t := by unfold kernel; positivity
  by_cases h0 : h (xy x₁ t) ≤ s ∧ h (xy x₂ t) ≤ s
  · rw [max_eq_right h0.1,max_eq_right h0.2,sub_self,abs_zero]; positivity
  have hlarge (w : ℝ) (hw : w ∈ Icc (x-1) (x+1)) : T < ‖xy w t‖ := by
    by_contra! hsmall
    have ht : |w-x| ≤ 1 := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
    have hh (u : ℝ) (hu : |u-x| ≤ 1) : h (xy u t) ≤ s := by
      have h := hS (xy u t) (by rw [Metric.mem_closedBall,dist_zero_right]; linarith [xy_near hu ht t])
      rw [Real.norm_eq_abs] at h; exact (le_abs_self _).trans (h.trans hs)
    exact h0 ⟨hh _ h₁,hh _ h₂⟩
  have hd (w : ℝ) (hw : w ∈ Icc (x-1) (x+1)) :
      HasDerivAt (fun a => h (xy a t)) (ed 1 h (xy w t)) w :=
    (hT _ (hlarge w hw)).1.1.hasFDerivAt.comp_hasDerivAt w (xy_deriv w t)
  have hem (u : ℝ) (hu : |u-x| ≤ 1) : u ∈ Icc (x-1) (x+1) :=
    ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [←Real.norm_eq_abs, ←Real.norm_eq_abs (x₁-x₂)]
  refine Convex.norm_image_sub_le_of_norm_deriv_le (f:=fun a => h (xy a t))
    (fun w hw => (hd w hw).differentiableAt) ?_ (convex_Icc _ _) (hem _ h₂) (hem _ h₁)
  intro w hw
  rw [(hd w hw).deriv,Real.norm_eq_abs]
  have htw := hT _ (hlarge w hw)
  exact kernel_bound hC (abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩) htw.2 htw.1.2


lemma horizontal_H (hb : Balanced q r) (p : ℝ) :
    ∃ C > (0:ℝ), ∃ T : ℝ, ∀ {s x x₁ x₂ : ℝ}, T ≤ s → |x₁-x| ≤ 1 → |x₂-x| ≤ 1 →
      |H (profile q r) p x₁ s - H (profile q r) p x₂ s| ≤ C * |x₁-x₂| := by
  obtain ⟨B,hB,h⟩ := hb.green_grad
  have he : ∀ᶠ z : ℂ in cobounded ℂ, DifferentiableAt ℝ (green q r) z ∧
      ‖fderiv ℝ (green q r) z - fderiv ℝ logN z‖ * ‖z‖^2 ≤ B := by
    filter_upwards [h, (tail_green hb).eventually (eventually_gt_atTop 0)] with z hz hg
    exact ⟨((green_off hb.radius).harmonic z hg.ne').1.differentiableAt (by norm_num),hz⟩
  obtain ⟨T,ht⟩ := horizontal_one (green_continuous q hb.radius) hB he
  obtain ⟨A,hA,h'⟩ := ref_decay (show (-2:ℝ) < 2 by norm_num)
  rw [ref_two] at h'
  obtain ⟨R,hr⟩ := horizontal_one slit_continuous hA (h'.mono fun _ hz => ⟨hz.1,hz.2.2⟩)
  let C := 10*(B+1)+10*(A+1)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C*(|kernelMass|+1),by positivity,max T R,?_⟩
  intro s x x₁ x₂ hs h₁ h₂
  rw [←add_sub_add_right_eq_sub _ _ (W (profile q r) p),←hb.clipped_exact,←hb.clipped_exact,
    ←integral_sub (hb.clipped_int x₁ s) (hb.clipped_int x₂ s), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((hb.clipped_int x₁ s).sub (hb.clipped_int x₂ s)).norm
    ((kernel_int x).const_mul (C*|x₁-x₂|)) ?_).trans ?_)
  · intro t
    simp only [Pi.sub_apply,Real.norm_eq_abs,clippedDiff,profile,G]
    rw [sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    apply (add_le_add (ht ((le_max_left _ _).trans hs) h₁ h₂ t)
      (hr ((le_max_right _ _).trans hs) h₁ h₂ t)).trans
    unfold C
    exact le_of_eq (by ring)
  · rw [integral_const_mul, kernel_integral, mul_right_comm C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (lt_add_one _).le) hc.le) (abs_nonneg _)

#print axioms horizontal_H
end Flux
end Split509
