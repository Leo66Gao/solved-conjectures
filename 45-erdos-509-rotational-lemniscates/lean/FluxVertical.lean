import WeakGraph
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Polynomial Real Set Metric Filter Topology MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace Split509.Weak

private lemma dilate_second {b : ℝ → ℝ} (hb : ContDiff ℝ 2 b) (t y : ℝ) :
    deriv (deriv (fun u => b (t*u))) y = deriv (deriv b) (t*y)*t*t := by
  have ht (x : ℝ) : HasDerivAt (fun u => t*u) t x := by
    simpa using (hasDerivAt_id' x).const_mul t
  have hd : deriv (fun u => b (t*u)) = fun x => deriv b (t*x)*t := by
    funext x
    exact ((hb.differentiable (by norm_num) (t*x)).hasDerivAt.comp x (ht x)).deriv
  have hd' : ContDiff ℝ 1 (deriv b) := hb.deriv'
  rw [hd]
  exact (((hd'.differentiable one_ne_zero (t*y)).hasDerivAt.comp y (ht y)).mul_const t).deriv

set_option maxHeartbeats 600000 in
private lemma remove_aux {b : ℝ → ℝ} (hb : ContDiff ℝ 2 b) (hsb : HasCompactSupport b)
    (hb0 : b 0 = 1) (hle : ∀ t, ‖b t‖ ≤ 1) {f g : ℂ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (ht : ∀ χ : ℝ → ℝ, ContDiff ℝ 2 χ → HasCompactSupport χ →
      (∫ z : ℂ, χ z.im * f z - deriv (deriv χ) z.im * g z) = 0) : (∫ z, f z) = 0 := by
  have hd : ContDiff ℝ 1 (deriv b) := hb.deriv'
  have hc := hd.continuous_deriv le_rfl
  obtain ⟨C,hC⟩ := hc.bounded_above_of_compact_support hsb.deriv.deriv
  let J := fun (t : ℝ) (z : ℂ) =>
    b (t*z.im) * f z - deriv (deriv b) (t*z.im)*t*t * g z
  have hm (t : ℝ) : AEStronglyMeasurable (J t) volume := by
    have h : Continuous (fun z : ℂ => t*z.im) := continuous_const.mul Complex.continuous_im
    exact (((hb.continuous.comp h).aestronglyMeasurable).mul hf.aestronglyMeasurable).sub
      ((((hc.comp h).mul continuous_const).mul continuous_const).aestronglyMeasurable.mul
        hg.aestronglyMeasurable)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ z : ℂ, ‖J t z‖ ≤ ‖f z‖ + C*‖g z‖ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) zero_lt_one)] with t ht'
    rw [mem_ball,dist_zero_right] at ht'
    filter_upwards with z
    dsimp only [J]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hle _)
    · rw [norm_mul,norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (by positivity) ht'.le).trans
          ((mul_le_of_le_one_right (norm_nonneg _) ht'.le).trans (hC _))) (norm_nonneg _)
  have hl : ∀ᵐ z : ℂ, Tendsto (fun t => J t z) (𝓝[>] 0) (𝓝 (f z)) := by
    filter_upwards with z
    have ha : Continuous (fun t : ℝ => t*z.im) := continuous_id.mul continuous_const
    have h : Continuous (fun t => J t z) := ((hb.continuous.comp ha).mul continuous_const).sub
      ((((hc.comp ha).mul continuous_id).mul continuous_id).mul continuous_const)
    simpa [J,hb0] using h.continuousWithinAt (x := 0) (s := Ioi (0 : ℝ)) |>.tendsto
  have ht' := tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall hm) he (hf.norm.add (hg.norm.const_mul C)) hl
  refine tendsto_nhds_unique ht' (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ht0 : t ≠ (0:ℝ) := (show 0 < t from ht').ne'
  have hs : HasCompactSupport (fun y => b (t*y)) := hsb.comp_smul ht0
  have hχ : ContDiff ℝ 2 (fun y : ℝ => b (t*y)) := hb.comp (contDiff_const.mul contDiff_id)
  have hx := ht (fun y => b (t*y)) hχ hs
  simp only [dilate_second hb] at hx
  exact hx.symm

/-- Exhaustion in the imaginary direction. The second derivative of the rescaled
cutoff is bounded uniformly and tends to zero; only integrability of the
*differences* is needed, with no flux hypothesis. -/
theorem remove_vertical {f g : ℂ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (ht : ∀ χ : ℝ → ℝ, ContDiff ℝ 2 χ → HasCompactSupport χ →
      (∫ z : ℂ, χ z.im * f z - deriv (deriv χ) z.im * g z) = 0) : (∫ z, f z) = 0 := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hb : ContDiff ℝ 2 b := b.contDiff (n := 2)
  refine remove_aux hb b.hasCompactSupport b.eventuallyEq_one.eq_of_nhds ?_ hf hg ht
  intro t
  rw [Real.norm_eq_abs,abs_of_nonneg b.nonneg]
  exact b.le_one

variable {q : ℂ[X]} {r : ℝ} {B : Test} {L : ℝ≥0}

/-- Integrability on each vertical line, not merely almost every line. -/
theorem diff_slice_int (hb : Balanced q r)
    (hl : ∀ x : ℝ, LipschitzWith L (fun s : ℝ => B (x,s))) (x : ℝ) :
    Integrable (fun y => B (x,profile q r x y) - B (x,G x y)) := by
  exact ((hb.integrable x).norm.const_mul (L:ℝ)).mono'
    (((hl x).continuous.comp (prof_cont hb.radius q x)).sub
      ((hl x).continuous.comp (G_cont x))).aestronglyMeasurable
    (Eventually.of_forall fun y => (hl x).norm_sub_le _ _)

theorem diff_prod (hb : Balanced q r) (hB : Continuous B) (hX : Horiz B)
    (hl : ∀ x : ℝ, LipschitzWith L (fun s : ℝ => B (x,s))) :
    Integrable (fun u : ℝ × ℝ => B (u.1,profile q r u.1 u.2) - B (u.1,G u.1 u.2)) := by
  obtain ⟨X,hX⟩ := hX
  obtain ⟨A,_,ha⟩ := hb.base
  have hI : Integrable ((Icc (-X) X).indicator (fun _ : ℝ => (L:ℝ)*A)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hc : Continuous (fun u : ℝ × ℝ => B (u.1,profile q r u.1 u.2) - B (u.1,G u.1 u.2)) :=
    (hB.comp (continuous_fst.prodMk (profile_growth hb.degree hb.radius).cont)).sub
      (hB.comp (continuous_fst.prodMk G_growth.cont))
  refine (hI.mul_prod integrable_inv_one_add_sq).mono' hc.aestronglyMeasurable ?_
  filter_upwards with u
  by_cases hx : u.1 ∈ Icc (-X) X
  · rw [indicator_of_mem hx, mul_assoc]
    exact ((hl u.1).norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left (ha _ _) L.coe_nonneg)
  · have hx' : X < |u.1| := not_le.mp (fun h => hx (abs_le.mp h))
    rw [indicator_of_notMem hx, hX (u.1,profile q r u.1 u.2) hx',
      hX (u.1,G u.1 u.2) hx', sub_self, norm_zero, zero_mul]

theorem diff_int (hb : Balanced q r) (hB : Continuous B) (hX : Horiz B)
    (hl : ∀ x : ℝ, LipschitzWith L (fun s : ℝ => B (x,s))) :
    Integrable (atGraph (green q r) B - atGraph slitGreen B) := by
  have h := (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mpr (diff_prod hb hB hX hl)
  simpa only [Function.comp_def, Complex.measurableEquivRealProd_apply, profile, G,
    to_plane, Pi.sub_def, atGraph] using h

theorem diff_fubini (hb : Balanced q r) (hB : Continuous B) (hX : Horiz B)
    (hl : ∀ x : ℝ, LipschitzWith L (fun s : ℝ => B (x,s))) :
    (∫ z, (atGraph (green q r) B - atGraph slitGreen B) z) =
    ∫ x, ∫ y, B (x,profile q r x y) - B (x,G x y) := by
  rw [← integral_prod _ (diff_prod hb hB hX hl),
    ← Measure.volume_eq_prod,
    ← Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding]
  simp only [Complex.measurableEquivRealProd_apply, profile, G, to_plane, Pi.sub_apply, atGraph]

#print axioms remove_vertical
#print axioms diff_slice_int
#print axioms diff_prod
#print axioms diff_int
#print axioms diff_fubini
end Split509.Weak
