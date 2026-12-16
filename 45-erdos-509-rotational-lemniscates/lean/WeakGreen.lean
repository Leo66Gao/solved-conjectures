import StarMean
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509

/-- Deficit of the vertical maximum expressed on the value half-plane.
For s ≥ 0 this is ∫ [(g-s)₊ − (G-s)₊] dy − W(p); the difference, not
the individual improper integrals, has meaning. -/
def H (g : Field2) (p x s : ℝ) : ℝ := (∫ y, hinge g G x y s) - deficit g p x
def dx (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (1,0)
def ds (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (0,1)

lemma Balanced.H_nonpos {q : ℂ[X]} {r p : ℝ} (hb : Balanced q r)
    (hs : StarInput (profile q r) p) (x s : ℝ) : H (profile q r) p x s ≤ 0 :=
  sub_nonpos.mpr (hinge_bound hb.degree hb.radius hs x s)

namespace Weak
variable {f g : ℂ → ℝ} {K : ℝ≥0} {z : ℂ}

def ed (e : ℂ) (f : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ f z e

lemma ed_meas (e : ℂ) (f : ℂ → ℝ) : Measurable (ed e f) :=
  (show Continuous (fun t : ℂ →L[ℝ] ℝ => t e) by fun_prop).measurable.comp
    (measurable_fderiv ℝ f)

lemma ed_bound (e z : ℂ) (hf : LipschitzWith K f) : ‖ed e f z‖ ≤ (K:ℝ) * ‖e‖ :=
  ((fderiv ℝ f z).le_opNorm e).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))

lemma ed_int (e : ℂ) (hf : LipschitzWith K f) (hs : HasCompactSupport f) :
    Integrable (ed e f) := by
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport f)
  · exact IntegrableOn.of_bound hs.isCompact.measure_lt_top (ed_meas e f).aestronglyMeasurable
      ((K:ℝ)*‖e‖) (Eventually.of_forall fun x => ed_bound e x hf)
  · intro x hx
    rw [ed,fderiv_of_notMem_tsupport ℝ hx];rfl

/-- Weak zero flux for a compactly supported Lipschitz field, by translated
difference quotients. The common support bound is needed for DCT. -/
theorem ed_zero (e : ℂ) (hf : LipschitzWith K f) (hs : HasCompactSupport f) :
    (∫ z, ed e f z) = 0 := by
  obtain ⟨B,hB⟩ := hs.isCompact.isBounded.exists_norm_le
  let S := closedBall (0:ℂ) (B + ‖e‖)
  let b := S.indicator (fun _ : ℂ => (K:ℝ) * ‖e‖)
  have hi : Integrable b := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)
  let Δ := fun (t : ℝ) (z : ℂ) => t⁻¹ * (f (z + t • e) - f z)
  have hf' : Integrable f := hf.continuous.integrable_of_hasCompactSupport hs
  have hme (t : ℝ) : Integrable (Δ t) := ((hf'.comp_add_right (t • e)).sub hf').const_mul _
  have hb : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᵐ z : ℂ, ‖Δ t z‖ ≤ b z := by
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) zero_lt_one)] with t ht ht'
    have hpos : 0 < |t| := abs_pos.mpr ht
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs] at ht'
    filter_upwards with z
    by_cases hz : z ∈ S
    · dsimp only [Δ]
      rw [show b z = (K:ℝ) * ‖e‖ from indicator_of_mem hz _,norm_mul,norm_inv,
        Real.norm_eq_abs,← dist_eq_norm,inv_mul_le_iff₀ hpos]
      refine (hf.dist_le_mul _ _).trans ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,Real.norm_eq_abs]
      exact le_of_eq (by ring)
    rw [show b z = 0 from indicator_of_notMem hz _]
    rw [show S = closedBall (0:ℂ) (B + ‖e‖) from rfl,mem_closedBall,dist_zero_right,not_le] at hz
    have h0 : f z = 0 := by
      by_contra hn
      linarith [hB z (subset_tsupport _ hn),norm_nonneg e]
    have h1 : f (z + t • e) = 0 := by
      by_contra hn
      have hh := norm_le_norm_sub_add z (z+t • e)
      rw [show z - (z+t • e) = -(t • e) by abel,norm_neg,norm_smul,Real.norm_eq_abs] at hh
      linarith [hB _ (subset_tsupport _ hn),mul_le_of_le_one_left (norm_nonneg e) ht'.le]
    dsimp only [Δ]
    rw [h0,h1,sub_self,mul_zero,norm_zero]
  have hl : ∀ᵐ z : ℂ, Tendsto (fun t => Δ t z) (𝓝[≠] 0) (𝓝 (ed e f z)) := by
    filter_upwards [hf.ae_differentiableAt (μ := volume)] with z hz
    have hray : HasDerivAt (fun t : ℝ => z+t • e) e 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const e).const_add z)
    have h : HasFDerivAt f (fderiv ℝ f z) (z + (0:ℝ) • e) := by simp [hz.hasFDerivAt]
    simpa [ed,Function.comp_def,smul_eq_mul,Δ] using
      (h.comp_hasDerivAt (f := fun t : ℝ => z + t • e) 0 hray).tendsto_slope_zero
  have ht := tendsto_integral_filter_of_dominated_convergence b
    (Eventually.of_forall fun t => (hme t).aestronglyMeasurable) hb hi hl
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards with t
  rw [show (∫ z, Δ t z) = _ from integral_const_mul _ _,
    integral_sub (hf'.comp_add_right _) hf',integral_add_right_eq_self,sub_self,mul_zero]

lemma compact_lip (hf : LocallyLipschitz f) (hs : HasCompactSupport f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨B,hB⟩ := hs.isCompact.isBounded.exists_norm_le
  obtain ⟨M,hM⟩ := hs.isCompact.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨L,hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:ℂ) (B+1))
  let C := (L : ℝ) + 2 * |M|
  have hC : 0 ≤ C := by unfold C; positivity
  have hm (x : ℂ) : ‖f x‖ ≤ |M| := by
    by_cases h : f x = 0
    · simp [h]
    exact (hM x (subset_tsupport _ h)).trans (le_abs_self _)
  refine ⟨C.toNNReal,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [Real.coe_toNNReal _ hC]
  by_cases hd : 1 ≤ dist x y
  · exact (dist_le_norm_add_norm _ _).trans ((add_le_add (hm x) (hm y)).trans
      ((show |M| + |M| ≤ C by unfold C; linarith [L.coe_nonneg]).trans
        (le_mul_of_one_le_right hC hd)))
  by_cases he : f x = f y
  · rw [he,dist_self];exact mul_nonneg hC dist_nonneg
  have hxy : ‖x‖ ≤ B+1 ∧ ‖y‖ ≤ B+1 := by
    rw [dist_eq_norm] at hd
    by_cases hx : f x = 0
    · have hy := hB y (subset_tsupport _ (show f y ≠ 0 from fun e => he (hx.trans e.symm)))
      constructor <;> linarith [norm_le_norm_sub_add x y]
    have hx' := hB x (subset_tsupport _ hx)
    rw [norm_sub_rev] at hd
    constructor <;> linarith [norm_le_norm_sub_add y x]
  refine (hL.dist_le_mul x (by rw [mem_closedBall,dist_zero_right];exact hxy.1) y
    (by rw [mem_closedBall,dist_zero_right];exact hxy.2)).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) dist_nonneg

end Weak
#print axioms Weak.ed_zero
end Split509
