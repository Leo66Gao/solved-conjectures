import Radial
open Real Set Metric Filter Topology MeasureTheory
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509
variable {v : ℂ → ℝ} {u z : ℂ} {ε R B : ℝ} {L : ℝ≥0}

def qlog (ε R : ℝ) (u z : ℂ) : ℝ := min (clipped ε u z) (log R)

lemma log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log x - log y ≤ (x-y)/y := by
  rw [← log_div hx.ne' hy.ne',sub_div,div_self hy.ne']
  exact log_le_sub_one_of_pos (div_pos hx hy)

lemma lip_qlog (he : 0 < ε) (u : ℂ) (R : ℝ) :
    LipschitzWith (Real.toNNReal ε⁻¹) (qlog ε R u) := by
  refine LipschitzWith.min_const (f:=clipped ε u) (LipschitzWith.of_le_add_mul' _ ?_) _
  intro x y
  let a := fun z : ℂ => max ε ‖z-u‖
  have ha (z : ℂ) : ε ≤ a z := le_max_left _ _
  have hx : LipschitzWith 1 a := by
    simpa only [dist_eq_norm,a] using ((LipschitzWith.dist_left u).const_max ε)
  have hy : a x - a y ≤ dist x y := by
    simpa using sub_le_iff_le_add'.mpr (hx.le_add_mul x y)
  apply sub_le_iff_le_add'.mp
  refine (log_tangent (he.trans_le (ha x)) (he.trans_le (ha y))).trans ?_
  rw [inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right hy (he.trans_le (ha y)).le).trans
    (div_le_div_of_nonneg_left dist_nonneg he (ha y))

lemma grad_log_rad (u : ℂ) (hz : 0 < ‖z-u‖) :
    HasGradientAt (fun x => log ‖x-u‖) ((‖z-u‖^2)⁻¹ • (z-u)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((((hasFDerivAt_id (𝕜 := ℝ) z).sub_const u).norm_sq).log
    (pow_ne_zero 2 hz.ne')).const_mul (2⁻¹ : ℝ)
  convert! h using 1
  · ext x; simp [log_pow]
  · ext x
    simp only [InnerProductSpace.toDual_apply_apply,real_inner_smul_left,innerSL_apply_apply,
      smul_apply,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      id_eq, smul_eq_mul, two_smul]
    ring

lemma grad_qlog (he : 0 < ε) (hr : ε ≤ R) (u : ℂ) :
    (∇ (qlog ε R u)) =ᵐ[volume] annField u ε R := by
  have hs (r : ℝ) : ∀ᵐ z : ℂ, ‖z-u‖ ≠ r := by
    rw [ae_iff]
    simpa only [ne_eq,not_not,Metric.sphere,dist_eq_norm] using
      Measure.addHaar_sphere volume u r
  filter_upwards [hs ε, hs R] with z hε hR
  have hC : ContinuousAt (fun x => ‖x-u‖) z := by fun_prop
  unfold annField
  rcases hε.lt_or_gt with h|h
  · rw [indicator_of_notMem (show ‖z-u‖ ∉ Ioc ε R from fun hz => hz.1.not_ge h.le)]
    refine ((hasGradientAt_const z (log ε)).congr_of_eventuallyEq ?_).gradient
    filter_upwards [hC.eventually (gt_mem_nhds h)] with x hx
    exact (by rw [qlog,clipped,max_eq_left (show ‖x-u‖ ≤ ε from le_of_lt hx),
      min_eq_left (log_le_log he hr)])
  rcases hR.lt_or_gt with h'|h'
  · rw [indicator_of_mem (show ‖z-u‖ ∈ Ioc ε R from ⟨h,h'.le⟩)]
    refine ((grad_log_rad u (he.trans h)).congr_of_eventuallyEq ?_).gradient
    filter_upwards [hC.eventually (lt_mem_nhds h),hC.eventually (gt_mem_nhds h')] with x hx hy
    change ε < ‖x-u‖ at hx
    change ‖x-u‖ < R at hy
    rw [qlog,clipped,max_eq_right hx.le,min_eq_left (log_le_log (he.trans hx) hy.le)]
  · rw [indicator_of_notMem (show ‖z-u‖ ∉ Ioc ε R from fun hz => h'.not_ge hz.2)]
    refine ((hasGradientAt_const z (log R)).congr_of_eventuallyEq ?_).gradient
    filter_upwards [hC.eventually (lt_mem_nhds h')] with x hx
    change R < ‖x-u‖ at hx
    rw [qlog,clipped,max_eq_right (hr.trans hx.le),min_eq_right (log_le_log (he.trans_le hr) hx.le)]

lemma integral_pair_localize (v : ℂ → ℂ) (ε R : ℝ) (hu : ‖u‖ ≤ B) :
    (∫ z in closedBall (0:ℂ) (R+B), inner ℝ (v z) (annField u ε R z)) =
    ∫ z, inner ℝ (v z) (annField u ε R z) := by
  rw [← integral_indicator measurableSet_closedBall]
  congr 1
  funext z
  by_cases h : z ∈ closedBall (0:ℂ) (R+B)
  · exact indicator_of_mem h _
  have hn : ‖z-u‖ ∉ Ioc ε R := by
    intro ht
    apply h
    rw [mem_closedBall,dist_zero_right]
    exact (norm_le_norm_sub_add z u).trans (add_le_add ht.2 hu)
  rw [indicator_of_notMem h]
  simp [annField,indicator_of_notMem hn]

lemma ann_pair_upper (he : 0 < ε) (hr : ε + 2*B ≤ R)
    {w : ℂ} (hu : ‖u‖ ≤ B) (hw : ‖w‖ ≤ B) :
    (∫ z in closedBall (0:ℂ) (R+B), inner ℝ (annField u ε R z) (annField w ε R z)) ≤
    2*π*(log R - circleAverage (clipped ε u) w ε) := by
  have hr' : ε ≤ R := by linarith [norm_nonneg u]
  have hgr : (fun z => inner ℝ (annField u ε R z) (annField w ε R z)) =ᵐ[volume]
      (fun z => inner ℝ (∇ (qlog ε R u) z) (annField w ε R z)) := by
    filter_upwards [grad_qlog he hr' u] with z hz
    rw [hz]
  rw [integral_pair_localize _ _ _ hw,integral_congr_ae hgr,radial_identity (lip_qlog he u R) w he hr']
  have hbot : circleAverage (qlog ε R u) w ε = circleAverage (clipped ε u) w ε := by
    apply circleAverage_congr_sphere
    intro z hz
    rw [mem_sphere,abs_of_pos he,dist_eq_norm] at hz
    have hz' : ‖z-u‖ ≤ R := by
      linarith [norm_sub_le z u,norm_le_norm_sub_add z w]
    exact min_eq_left (log_le_log (he.trans_le (le_max_left _ _)) (max_le hr' hz'))
  have htop : circleAverage (qlog ε R u) w R ≤ log R := by
    have hi := (lip_qlog he u R).continuous.continuousOn.circleIntegrable (he.trans_le hr').le (c:=w)
    exact (circleAverage_mono hi (circleIntegrable_const (log R) w R)
      (fun z _ => min_le_right _ _)).trans (circleAverage_const _ _ _).le
  rw [hbot]
  gcongr
#print axioms ann_pair_upper
end Split509
