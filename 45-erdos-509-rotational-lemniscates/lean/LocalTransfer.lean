import Normalized

open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}

variable {S : Set ℂ} {o w₀ : ℂ} {T B H : ℝ} {v u₀ : ℂ → ℝ} {L : ℝ≥0}

lemma pairing_local (hv : EqOn v u₀ (closedBall 0 T)) (hu : LipschitzWith L u₀) :
    pairing (planeOf v) (planeOf v) T = energyBall u₀ T := by
  rw [← ball_pairing hu,pairing,pairing]
  apply setIntegral_congr_fun
  · exact (isOpen_lt (show Continuous (fun z : ℝ × ℝ => ‖xy z.1 z.2‖) by
      unfold xy;fun_prop) continuous_const).measurableSet
  intro z hz
  have he : v =ᶠ[𝓝 (xy z.1 z.2)] u₀ := by
    have hh : xy z.1 z.2 ∈ ball (0:ℂ) T := by rw [mem_ball,dist_zero_right];exact hz
    filter_upwards [isOpen_ball.mem_nhds hh] with w hw
    exact hv (ball_subset_closedBall hw)
  have h1 : (fun x => planeOf v x z.2) =ᶠ[𝓝 z.1] (fun x => planeOf u₀ x z.2) :=
    he.comp_tendsto (show Continuous (fun x => xy x z.2) by unfold xy;fun_prop).continuousAt
  have h2 : planeOf v z.1 =ᶠ[𝓝 z.2] planeOf u₀ z.1 :=
    he.comp_tendsto (xy_cont z.1).continuousAt
  rw [dotGrad,dotGrad,h1.deriv_eq,h2.deriv_eq]

variable {u : ℂ}
lemma large_local (hv : LipschitzWith L v) (hu : ‖u‖ ≤ B)
    (hd : 0 < d) (ht : 2*B + H ≤ T) (ht' : 2*B + 2*B/d < T)
    (hinf : ∀ z, ‖z‖ ≤ T → H ≤ ‖z‖ → log ‖z‖ - log a - d ≤ v z) :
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
  have hzu : ‖z‖ ≤ T := by linarith [norm_le_norm_sub_add z u]
  linarith [hinf z hzu (by linarith)]

/-- A trial may depend on the target accuracy. It only has to be small on the
compact set and have the correct lower bound at infinity. Its energy may be
bounded on an arbitrary unbounded sequence of balls. -/
theorem cap_upper_local (hc : IsCompact S) (o w : ℂ) (hw : 0 < ‖w‖) (ha : 0 < a)
    (h : ∀ d : ℝ, 0 < d → ∃ (v : ℂ → ℝ) (H : ℝ), LocallyLipschitz v ∧
      (∀ z ∈ S, v ((z-o)/w) ≤ d) ∧
      (∀ z, H ≤ ‖z‖ → log ‖z‖ - log a - d ≤ v z) ∧
      ∃ᶠ T in atTop, pairing (planeOf v) (planeOf v) T ≤ 2*π*(log T - log a + d)) :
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

  obtain ⟨f,H,hf,hz,hinf,hen⟩ := h d hd
  obtain ⟨T,ht,ht₁,ht₂,ht₃⟩ := (hen.and_eventually ((eventually_ge_atTop (2*B+H)).and
    ((eventually_gt_atTop (2*B+2*B/d)).and (eventually_ge_atTop (1+3*B))))).exists
  obtain ⟨L,hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall (0:ℂ) T)
  obtain ⟨v,hv,heq⟩ := hL.extend_real
  rw [pairing_local heq hv] at ht
  let ε := min 1 (d/(L+1))
  have he : 0 < ε := by unfold ε;positivity
  have he' : ε ≤ 1 := min_le_left _ _
  have hs : L*ε ≤ d := by
    have hh := (le_div_iff₀ (by positivity : 0 < (L:ℝ)+1)).mp (min_le_right (1:ℝ) (d/(L+1)))
    change ε*(L+1) ≤ d at hh
    linarith
  have hinf' (z : ℂ) (h1 : ‖z‖ ≤ T) (h2 : H ≤ ‖z‖) : log ‖z‖ - log a - d ≤ v z := by
    rw [←heq (show z ∈ closedBall (0:ℂ) T by rwa [mem_closedBall,dist_zero_right])]
    exact hinf z h2
  have hz' (z : ℂ) (h : z ∈ S) : v ((z-o)/w) ≤ d := by
    rw [← heq (show (z-o)/w ∈ closedBall (0:ℂ) T by
      rw [mem_closedBall,dist_zero_right]
      linarith [hB z h])]
    exact hz z h
  refine ⟨ε,he,?_⟩
  intro n hn z hz''
  have hu (i : Fin n) : ‖(z i-o)/w‖ ≤ B := hB _ (hz'' i)
  have hav (i : Fin n) : log T - log a - 4*d ≤
      circleAverage v ((z i-o)/w) (T-B) - circleAverage v ((z i-o)/w) ε := by
    linarith [large_local hv (hu i) hd ht₁ ht₂ hinf',small_average hv he (hz' _ (hz'' i)) hs]
  have hr : ε + 2*B ≤ T-B := by linarith
  have ht' : energyBall v (T-B+B) ≤ 2*π*(log T - log a + d) := by rwa [sub_add_cancel]
  have hlog := log_le_log (show 0 < T-B by linarith) (show T-B ≤ T by linarith)
  refine (finite_comparison hv he hb hr hn (fun i => (z i-o)/w) hu hav ht').trans ?_
  unfold d
  linarith

variable {w : ℂ}
lemma trial_local_energy (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (hs : StarInput (profile q r) p) (ht : Regularity (profile q r) p)
    (he : UpperPlanar (profile q r) p)
    (hd : 0 < d) :
    ∀ᶠ T in atTop, pairing (trial (profile q r) p) (trial (profile q r) p) T ≤ 2*π*(log T - log (ratio p) + d) := by
  obtain ⟨flux,hf,hb⟩ := he.balance
  have hu := (((exhaust ht.areaInt).sub_const (∫ x, projected (profile q r) p x)).add hf).add he.slit
  simp only [add_zero] at hu
  have hh := hu.eventually_lt_const
    ((residual_total hn hr hs ht).trans_lt (show 0 < 2 * π * d by positivity))
  filter_upwards [hh,hb] with T ht' hT
  unfold referenceEnergy at ht'
  linarith

theorem local_side_bound (hm : q.Monic) (hn : q.natDegree ≠ 0)
    (hr : 0 < r) (hw : ‖w‖ = r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile (pulled q o w) r) p)
    (ht : Regularity (profile (pulled q o w) r) p)
    (he : UpperPlanar (profile (pulled q o w) r) p)
    (hl : LocallyLipschitz (trialC (pulled q o w) r p)) :
    cap (side q r o w p) ≤ r * ratio p := by
  have hw' : 0 < ‖w‖ := hw.symm ▸ hr
  have hw0 := norm_pos_iff.mp hw'
  have ha : 0 < ratio p := by unfold ratio;linarith
  refine le_trans (cap_upper_local (side_compact hn r o w p) o w hw' ha ?_) (by rw [hw])
  intro d hd
  let v := trialC (pulled q o w) r p
  let P := fun z : ℂ => log ‖z‖ - log (ratio p) - d ≤ v z
  have hb : IsBounded {z | P z}ᶜ := by
    rw [isBounded_def, compl_compl]
    exact trial_lower_at_infinity hm hn hr o hw hp hp' hd
  obtain ⟨B,hB⟩ := hb.exists_norm_le
  have hpn : (pulled q o w).natDegree ≠ 0 := by rwa [pulled_degree hw0]
  have hu : planeOf v = trial (profile (pulled q o w) r) p := by
    ext x y;simp [v,planeOf,trialC,trial,profile]
  refine ⟨v,B+1,hl,?_,?_,?_⟩
  · intro z hz
    have hx : ((z-o)/w).re ≤ p := hz.2
    have hz' := (pulled_body (q:=q) (r:=r) (z:=z) (o:=o) hw0).mpr hz.1
    unfold v trialC
    rw [green_zero hz',transplant_zero hp hx]
    exact hd.le
  · intro z hz
    by_contra ht'
    exact (hB z ht').not_gt (by linarith)

  · rw [hu]
    exact (trial_local_energy hpn hr hs ht he hd).frequently
#print axioms local_side_bound
end Split509
