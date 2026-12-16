import Gram
open Real Set Metric Filter Topology MeasureTheory
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509
variable {v : ℂ → ℝ} {u z : ℂ} {ε R B : ℝ} {L : ℝ≥0}

variable {d a T H : ℝ} {S : Set ℂ}

lemma small_average (hv : LipschitzWith L v) (he : 0 < ε) (hz : v u ≤ d)
    (hs : L*ε ≤ d) : circleAverage v u ε ≤ 2*d := by
  refine (circleAverage_mono (hv.continuous.continuousOn.circleIntegrable he.le)
    (circleIntegrable_const (2*d) u ε) ?_).trans (circleAverage_const _ _ _).le
  intro z h
  rw [mem_sphere,abs_of_pos he] at h
  have ht := hv.le_add_mul z u
  rw [h] at ht
  linarith

lemma large_average (hv : LipschitzWith L v) (hu : ‖u‖ ≤ B)
    (hd : 0 < d) (ht : 2*B + H ≤ T) (ht' : 2*B + 2*B/d < T)
    (hinf : ∀ z, H ≤ ‖z‖ → log ‖z‖ - log a - d ≤ v z) :
    log T - log a - 2*d ≤ circleAverage v u (T-B) := by
  have hb : 0 ≤ B := (norm_nonneg u).trans hu
  have hp : 0 < T - 2*B := by linarith [div_nonneg (show 0 ≤ 2*B by positivity) hd.le]
  have h := log_tangent (show 0 < T by linarith) hp
  have hx : (T - (T-2*B))/(T-2*B) ≤ d := by
    rw [div_le_iff₀ hp]
    have := (div_lt_iff₀ hd).mp (show 2*B/d < T - 2*B by linarith)
    linarith
  have hr : 0 < T-B := by linarith
  rw [← circleAverage_const (log T - log a - 2*d) u (T-B)]
  refine circleAverage_mono (circleIntegrable_const _ _ _)
    (hv.continuous.continuousOn.circleIntegrable hr.le) ?_
  intro z hz
  rw [mem_sphere,abs_of_pos hr,dist_eq_norm] at hz
  have hz' : T-2*B ≤ ‖z‖ := by linarith [norm_sub_le z u]
  have hlog := log_le_log hp hz'
  linarith [hinf z (by linarith)]

/-- A trial may depend on the target accuracy. It only has to be small on the
compact set and have the correct lower bound at infinity. Its energy may be
bounded on an arbitrary unbounded sequence of balls. -/
theorem cap_upper_trial (hc : IsCompact S) (o w : ℂ) (hw : 0 < ‖w‖) (ha : 0 < a)
    (h : ∀ d : ℝ, 0 < d → ∃ (L : ℝ≥0) (v : ℂ → ℝ) (H : ℝ), LipschitzWith L v ∧
      (∀ z ∈ S, v ((z-o)/w) ≤ d) ∧
      (∀ z, H ≤ ‖z‖ → log ‖z‖ - log a - d ≤ v z) ∧
      ∃ᶠ T in atTop, energyBall v T ≤ 2*π*(log T - log a + d)) :
    cap S ≤ ‖w‖ * a := by
  rcases S.eq_empty_or_nonempty with h0|hne
  · subst S
    refine le_trans (b := 0) ?_ (mul_pos hw ha).le
    exact csInf_le (show BddBelow (scales ∅) from ⟨0,fun _ h => h.1⟩)
      ⟨le_rfl,Polynomial.X,Polynomial.monic_X, by simp, empty_subset _⟩
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (f := fun z => (z-o)/w) (by fun_prop)
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB _ hne.choose_spec)
  apply cap_from_circleEnergy ha hne o w hw
  intro δ hδ
  let d := δ / 9
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨L,v,H,hv,hz,hinf,hen⟩ := h d hd
  let ε := d / (L+1)
  have he : 0 < ε := by unfold ε; positivity
  have hs : L*ε ≤ d := by
    unfold ε
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨T,ht,ht₁,ht₂,ht₃⟩ := (hen.and_eventually ((eventually_ge_atTop (2*B+H)).and
    ((eventually_gt_atTop (2*B+2*B/d)).and (eventually_ge_atTop (ε+3*B))))).exists
  refine ⟨ε,he,?_⟩
  intro n hn z hz'
  have hu (i : Fin n) : ‖(z i-o)/w‖ ≤ B := hB _ (hz' i)
  have hav (i : Fin n) : log T - log a - 4*d ≤
      circleAverage v ((z i-o)/w) (T-B) - circleAverage v ((z i-o)/w) ε := by
    linarith [large_average hv (hu i) hd ht₁ ht₂ hinf,small_average hv he (hz _ (hz' i)) hs]
  have hr : ε + 2*B ≤ T-B := by linarith
  have ht' : energyBall v (T-B+B) ≤ 2*π*(log T - log a + d) := by rwa [sub_add_cancel]
  have hlog := log_le_log (show 0 < T-B by linarith) (show T-B ≤ T by linarith)
  refine (finite_comparison hv he hb hr hn (fun i => (z i-o)/w) hu hav ht').trans ?_
  unfold d
  linarith
#print axioms cap_upper_trial
end Split509
