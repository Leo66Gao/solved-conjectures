import Fekete
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

open Real Set Metric Filter Topology MeasureTheory
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509

def axis (θ : ℝ) : ℂ := Complex.exp (θ*Complex.I)
@[simp] lemma axis_norm (θ : ℝ) : ‖axis θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma ray (u : ℂ) (r θ : ℝ) : circleMap u r θ = u + r • axis θ := by
  simp [circleMap,axis, Complex.real_smul]
lemma polar_ray (u : ℂ) (p : ℝ × ℝ) :
    u + Complex.polarCoord.symm p = circleMap u p.1 p.2 := by
  simp [Complex.polarCoord_symm_apply,circleMap,Complex.exp_mul_I]
lemma lip_ray (u : ℂ) (θ : ℝ) : LipschitzWith 1 (fun t => circleMap u t θ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  rw [ray,ray,dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul,norm_smul, axis_norm,dist_eq_norm]; simp
lemma ray_average (v : ℂ → ℝ) (u : ℂ) (r : ℝ) :
    (∫ θ in Ioo (-π) π, v (circleMap u r θ)) = 2*π*circleAverage v u r := by
  have hp := ((periodic_circleMap u r).comp v).intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring,zero_add] at hp
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    circleAverage_def, smul_eq_mul,← mul_assoc, mul_inv_cancel₀ (by positivity),one_mul]
  exact hp

def annField (u : ℂ) (ε R : ℝ) (z : ℂ) :=
  (Ioc ε R).indicator (fun t : ℝ => (t^2)⁻¹ • (z-u)) ‖z-u‖

def along (v : ℂ → ℝ) (u z : ℂ) :=
  deriv (fun t : ℝ => v (u + t • (‖z-u‖⁻¹ • (z-u)))) ‖z-u‖

def radPair (v : ℂ → ℝ) (u : ℂ) (ε R : ℝ) (z : ℂ) :=
  (Ioc ε R).indicator (fun t : ℝ => t⁻¹ * along v u z) ‖z-u‖

variable {v : ℂ → ℝ} {u z : ℂ} {ε R : ℝ} {L : ℝ≥0}

lemma ann_d (he : 0 < ε) (hd : DifferentiableAt ℝ v z) (u : ℂ) (R : ℝ) :
    inner ℝ (∇ v z) (annField u ε R z) = radPair v u ε R z := by
  unfold annField radPair along
  rw [inner_gradient_left]
  by_cases h : ‖z-u‖ ∈ Ioc ε R
  · rw [indicator_of_mem h,indicator_of_mem h]
    have hn := (he.trans h.1).ne'
    let U := ‖z-u‖⁻¹ • (z-u)
    let f := fun t : ℝ => u + t • U
    have hz : f ‖z-u‖ = z := by unfold f U; rw [smul_inv_smul₀ hn, add_sub_cancel]
    have hd' : HasDerivAt f U ‖z-u‖ := by
      simpa only [one_smul] using (((hasDerivAt_id' ‖z-u‖).smul_const U).const_add u)
    have hdf : HasFDerivAt v (fderiv ℝ v z) (f ‖z-u‖) := by rw [hz]; exact hd.hasFDerivAt
    have heq := (hdf.comp_hasDerivAt _ hd').deriv
    change _ = _ * deriv (v ∘ f) ‖z-u‖
    rw [heq]
    unfold U; rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul, ← inv_pow, sq, mul_assoc]
  · rw [indicator_of_notMem h,indicator_of_notMem h,map_zero]

lemma polar_pair (v : ℂ → ℝ) (u : ℂ) (ε R r θ : ℝ) (hr : 0 < r) :
    r • radPair v u ε R (circleMap u r θ) =
    (Ioc ε R).indicator (fun t => deriv (fun s => v (circleMap u s θ)) t) r := by
  have hd : circleMap u r θ - u = r • axis θ := by rw [ray,add_sub_cancel_left]
  have hn : ‖circleMap u r θ - u‖ = r := by simp [hd,abs_of_pos hr]
  rw [radPair,hn]
  by_cases h : r ∈ Ioc ε R
  · rw [indicator_of_mem h,indicator_of_mem h,smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hr.ne',one_mul,along,hn,hd,inv_smul_smul₀ hr.ne']
    simp_rw [ray]
  · rw [indicator_of_notMem h, indicator_of_notMem h,smul_zero]


lemma radial_identity (hv : LipschitzWith L v) (u : ℂ) (he : 0 < ε) (hr : ε ≤ R) :
    (∫ z, inner ℝ (∇ v z) (annField u ε R z)) =
      2*π*(circleAverage v u R - circleAverage v u ε) := by
  let D := fun p : ℝ × ℝ => deriv (fun s => v (circleMap u s p.2)) p.1
  have hm : Measurable D := by
    let f := fun θ r : ℝ => v (circleMap u r θ)
    have hc : Continuous (Function.uncurry f) := by
      unfold Function.uncurry f circleMap
      exact hv.continuous.comp (by fun_prop)
    have hh := (measurable_deriv_with_param (f:=f) hc).comp (measurable_swap (α:=ℝ) (β:=ℝ))
    exact hh
  have hi : IntegrableOn D (Ioc ε R ×ˢ Ioo (-π) π) ((volume : Measure ℝ).prod volume) := by
    refine IntegrableOn.of_bound ?_ hm.aestronglyMeasurable (L:ℝ) ?_
    · rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top (measure_Ioc_lt_top) (measure_Ioo_lt_top)
    · filter_upwards with p
      simpa only [mul_one,D,Function.comp_def] using (norm_deriv_le_of_lipschitz (x₀:=p.1) (hv.comp (lip_ray u p.2)))
  have heq : (fun z => inner ℝ (∇ v z) (annField u ε R z)) =ᵐ[volume] radPair v u ε R :=
    (hv.ae_differentiableAt (μ := volume)).mono (fun _ hz => ann_d he hz u R)
  rw [integral_congr_ae heq, ← integral_add_left_eq_self (radPair v u ε R) u,
    ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have hid : EqOn (fun p : ℝ × ℝ => p.1 • radPair v u ε R (u + Complex.polarCoord.symm p))
      ((Ioc ε R ×ˢ (univ : Set ℝ)).indicator D) (Ioi 0 ×ˢ Ioo (-π) π) := by
    intro p hp
    dsimp only
    rw [polar_ray,polar_pair _ _ _ _ _ _ hp.1]
    simp only [indicator,D,mem_prod,mem_univ,and_true]
  have hset : Ioi (0 : ℝ) ×ˢ Ioo (-π) π ∩ Ioc ε R ×ˢ univ = Ioc ε R ×ˢ Ioo (-π) π := by
    ext x; simp only [mem_inter_iff,mem_prod,mem_univ,and_true,mem_Ioi,mem_Ioc]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨he.trans h.1.1,h.2⟩,h.1⟩⟩
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hid,
    setIntegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),hset]
  change (∫ p in Ioc ε R ×ˢ Ioo (-π) π, D p ∂(volume : Measure ℝ).prod volume) = _
  unfold IntegrableOn at hi
  rw [← Measure.prod_restrict] at hi ⊢
  rw [integral_prod_symm D hi]
  have hθ (θ : ℝ) : ∫ t in Ioc ε R, D (t,θ) = v (circleMap u R θ) - v (circleMap u ε θ) := by
    rw [← intervalIntegral.integral_of_le hr]
    exact ((hv.comp (lip_ray u θ)).lipschitzOnWith.absolutelyContinuousOnInterval).integral_deriv_eq_sub
  have hi' (r : ℝ) : IntegrableOn (fun θ => v (circleMap u r θ)) (Ioo (-π) π) :=
    (hv.continuous.comp (continuous_circleMap u r)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  simp_rw [hθ]
  rw [integral_sub (hi' R) (hi' ε), ray_average,ray_average, mul_sub]

#print axioms radial_identity
end Split509
