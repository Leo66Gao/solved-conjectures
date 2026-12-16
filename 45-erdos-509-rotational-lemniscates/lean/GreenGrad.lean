import Centered
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Convex.Deriv
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}


lemma grad_inverse_decay {f g : ℂ → ℝ} (hf : ContDiffAt ℝ 1 f 0)
    (he : ∀ᶠ z : ℂ in cobounded ℂ, g z = Real.log ‖z‖ + f z⁻¹) :
    ∃ C > 0, ∀ᶠ z : ℂ in cobounded ℂ,
      ‖fderiv ℝ g z - fderiv ℝ (fun u : ℂ => Real.log ‖u‖) z‖ * ‖z‖^2 ≤ C := by
  let C := ‖fderiv ℝ f 0‖ + 1
  have hc : ‖fderiv ℝ f 0‖ < C := lt_add_one _
  have hn := (hf.continuousAt_fderiv (by norm_num)).norm
  refine ⟨C,(norm_nonneg _).trans_lt hc,?_⟩
  have ht := tendsto_inv₀_cobounded (α:=ℂ)
  have he' : ∀ᶠ z : ℂ in cobounded ℂ,
      g =ᶠ[𝓝 z] ((fun u : ℂ => Real.log ‖u‖) + f ∘ Inv.inv) := by
    have hb : IsBounded {z : ℂ | g z = Real.log ‖z‖ + f z⁻¹}ᶜ := by
      rw [isBounded_def,compl_compl]; exact he
    obtain ⟨A,hA⟩ := hb.exists_norm_le
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop A)] with z hz
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with u hu
    by_contra h
    exact (hA u h).not_gt hu
  filter_upwards [he',ht.eventually (hn.eventually (gt_mem_nhds hc)),
    ht.eventually (hf.eventually (by norm_num)),
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)] with z hz hC hdf hz'
  have hu : z ≠ 0 := norm_pos_iff.mp hz'
  have hd : DifferentiableAt ℝ (fun u : ℂ => Real.log ‖u‖) z :=
    (differentiableAt_id.norm ℂ hu).log (norm_ne_zero_iff.mpr hu)
  have hinv := (hasDerivAt_inv hu).hasFDerivAt.restrictScalars ℝ
  have hdf' := hdf.differentiableAt (by norm_num)
  rw [hz.fderiv_eq, fderiv_add hd (hdf'.comp z hinv.differentiableAt),
    add_sub_cancel_left, fderiv_comp _ hdf' hinv.differentiableAt, hinv.fderiv]
  refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (sq_nonneg _)).trans ?_
  rw [ContinuousLinearMap.norm_restrictScalars,ContinuousLinearMap.norm_toSpanSingleton,
    norm_neg,norm_inv,norm_pow,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
  exact hC.le

lemma Balanced.green_grad (hb : Balanced q r) : ∃ C > 0, ∀ᶠ z : ℂ in cobounded ℂ,
    ‖fderiv ℝ (green q r) z - fderiv ℝ (fun u : ℂ => Real.log ‖u‖) z‖ * ‖z‖^2 ≤ C := by
  let f (z : ℂ) := (q.natDegree : ℝ)⁻¹ * (log ‖q.reverse.eval z‖ - log (r^q.natDegree))
  have hq : q.reverse.eval 0 ≠ 0 := by
    rw [←coeff_zero_eq_eval_zero,coeff_zero_reverse]
    exact norm_pos_iff.mp (by rw [hb.leading];exact pow_pos hb.radius _)
  have hc : ContDiffAt ℝ 1 (fun z => q.reverse.eval z) 0 :=
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q.reverse 0 (mem_univ _)).contDiffAt.restrict_scalars ℝ
  have hf : ContDiffAt ℝ 1 f 0 :=
    contDiffAt_const.mul (((hc.norm ℂ hq).log (norm_ne_zero_iff.mpr hq)).sub contDiffAt_const)
  apply grad_inverse_decay hf
  have ht := q.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hb.degree))
    (tendsto_norm_cobounded_atTop (E := ℂ))
  filter_upwards [ht.eventually (eventually_ge_atTop (r^q.natDegree)),
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0),
    tendsto_inv₀_cobounded.eventually (hc.continuousAt.eventually_ne hq)] with z hv hz hn
  let _ : Invertible z := invertibleOfNonzero (norm_pos_iff.mp hz)
  have he : q.reverse.eval z⁻¹ * z^q.natDegree = q.eval z := by
    simpa only [eval₂_id,invOf_eq_inv] using eval₂_reverse_mul_pow (RingHom.id ℂ) z q
  have hd : 0 < (q.natDegree : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb.degree
  unfold f green
  rw [max_eq_right hv,←he,norm_mul,norm_pow,
    log_mul (norm_ne_zero_iff.mpr hn) (by positivity),log_pow]
  field_simp
  ring
#print axioms Balanced.green_grad
end Split509
