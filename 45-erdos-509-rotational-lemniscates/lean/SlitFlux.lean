import Joukowski
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {o w z : ℂ} {r p s x d : ℝ}

def ann (T : ℝ) : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ ≤ T}
lemma ann_meas (T : ℝ) : MeasurableSet (ann T) :=
  (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)

lemma ann_ker {T : ℝ} {w : ℂ} (hw : w ∈ ann T) :
    inner ℝ (annField 0 1 T w) (annField 0 1 T w) = (‖w‖^2)⁻¹ := by
  have hn := zero_lt_one.trans hw.1
  unfold annField
  rw [sub_zero,indicator_of_mem (show ‖w‖ ∈ Ioc 1 T from hw),real_inner_self_eq_norm_sq,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp

lemma ann_int {T : ℝ} (ht : 1 ≤ T) : IntegrableOn (fun w : ℂ => (‖w‖^2)⁻¹) (ann T) := by
  have h : ann T ⊆ closedBall (0:ℂ) T := by
    intro w hw;rw [mem_closedBall,dist_zero_right];exact hw.2
  refine ((field_integrable zero_lt_one ht 0 0 T).mono_set h).congr_fun ?_ (ann_meas T)
  exact fun _ hw => ann_ker hw

lemma ann_log {T : ℝ} (ht : 1 ≤ T) :
    (∫ w in ann T, (‖w‖^2)⁻¹) = 2*π*log T := by
  have hpair : ∀ᵐ w : ℂ, (ann T).indicator (fun z => (‖z‖^2)⁻¹) w =
      inner ℝ (∇ (qlog 1 T 0) w) (annField 0 1 T w) := by
    filter_upwards [grad_qlog zero_lt_one ht 0] with w hw
    rw [hw]
    by_cases h : w ∈ ann T
    · rw [indicator_of_mem h,ann_ker h]
    · have h' : ‖w‖ ∉ Ioc 1 T := h
      rw [indicator_of_notMem h]
      simp [annField,indicator_of_notMem h']
  have htop : circleAverage (qlog 1 T 0) 0 T = log T := by
    rw [← circleAverage_const (log T) 0 T]
    apply circleAverage_congr_sphere
    intro w hw
    rw [mem_sphere,dist_zero_right,abs_of_pos (zero_lt_one.trans_le ht)] at hw
    simp [qlog,clipped, hw,max_eq_right ht]
  have hbot : circleAverage (qlog 1 T 0) 0 1 = 0 := by
    rw [← circleAverage_const (0:ℝ) 0 1]
    apply circleAverage_congr_sphere
    intro w hw
    rw [mem_sphere,dist_zero_right,abs_one] at hw
    simp [qlog,clipped,hw,min_eq_left (log_nonneg ht)]
  rw [← integral_indicator (ann_meas _),integral_congr_ae hpair,
    radial_identity (lip_qlog zero_lt_one 0 T) 0 zero_lt_one ht,htop,hbot,sub_zero]

lemma outer_radius (hp : -2 < p) (hp' : p < 2) (hw : 1 < ‖w‖) :
    |‖jouk p w‖ - ratio p * ‖w‖| ≤ 3 := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  have hb : ratio p ≤ 1 := by unfold ratio;linarith
  have hm : |midpoint p| ≤ 2 := by rw [abs_le];unfold midpoint;constructor <;> linarith
  have he := abs_norm_sub_norm_le (jouk p w) ((ratio p : ℂ)*w)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
    show jouk p w - (ratio p : ℂ)*w = (midpoint p : ℂ) + (ratio p : ℂ)*w⁻¹ by
      unfold jouk;ring] at he
  refine he.trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos ha]
  linarith [mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hw.le) ha.le]

lemma comparison_ann (hp : -2 < p) (hp' : p < 2) {R : ℝ} (hR : 5 ≤ R) :
    2*π*log ((R-4)/ratio p) ≤ pairing (U p) (U p) R ∧
    pairing (U p) (U p) R ≤ 2*π*log ((R+4)/ratio p) := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  have hb : ratio p ≤ 1 := by unfold ratio;linarith
  have h₁ : 1 ≤ (R-4)/ratio p := (le_div_iff₀ ha).mpr (by linarith)
  have h₂ : 1 ≤ (R+4)/ratio p := (le_div_iff₀ ha).mpr (by linarith)
  have hsub : ann ((R-4)/ratio p) ⊆ preDisk p R := by
    intro w hw
    refine ⟨hw.1,?_⟩
    linarith [ (le_div_iff₀ ha).mp hw.2, (abs_le.mp (outer_radius hp hp' hw.1)).2]
  have hsup : preDisk p R ⊆ ann ((R+4)/ratio p) := by
    intro w hw
    refine ⟨hw.1,(le_div_iff₀ ha).mpr ?_⟩
    linarith [hw.2,(abs_le.mp (outer_radius hp hp' hw.1)).1]
  rw [ref_energy hp,← ann_log h₁,← ann_log h₂]
  exact ⟨setIntegral_mono_set ((ann_int h₂).mono_set hsup)
      (Eventually.of_forall (fun _ => by exact inv_nonneg.mpr (sq_nonneg _))) (Eventually.of_forall hsub),
    setIntegral_mono_set (ann_int h₂)
      (Eventually.of_forall (fun _ => by exact inv_nonneg.mpr (sq_nonneg _))) (Eventually.of_forall hsup)⟩

lemma log_reference (a c : ℝ) (ha : 0 < a) :
    Tendsto (fun R : ℝ => 2*π*log ((R+c)/a) - referenceEnergy a R) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => 1+c/R) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=c)).div_atTop tendsto_id).const_add (1:ℝ)
  have h := (ht.log one_ne_zero).const_mul (2*π)
  rw [log_one,mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (-c)] with R hR hRc
  rw [show 1+c/R = (R+c)/R by rw [add_div,div_self hR.ne'],
    log_div (by linarith : R+c ≠ 0) hR.ne',log_div (by linarith : R+c ≠ 0) ha.ne',referenceEnergy]
  ring

theorem slit_limit (hp : -2 < p) (hp' : p < 2) :
    Tendsto (fun R => pairing (U p) (U p) R - referenceEnergy (ratio p) R) atTop (𝓝 0) := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (log_reference _ (-4) ha) (log_reference _ 4 ha)
  · filter_upwards [eventually_ge_atTop 5] with R hR
    exact sub_le_sub (comparison_ann hp hp' hR).1 le_rfl
  · filter_upwards [eventually_ge_atTop 5] with R hR
    exact sub_le_sub (comparison_ann hp hp' hR).2 le_rfl
#print axioms slit_limit
end Split509
