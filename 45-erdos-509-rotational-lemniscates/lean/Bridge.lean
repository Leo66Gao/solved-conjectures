import TrialInfinity
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {o w z : ℂ} {r p s x d : ℝ}

variable {v : ℂ → ℝ} {L : ℝ≥0}
def planeOf (v : ℂ → ℝ) : Field2 := fun x y => v (xy x y)

lemma pairing_grad (hd : DifferentiableAt ℝ v z) :
    dotGrad (planeOf v) (planeOf v) (z.re,z.im) = ‖∇ v z‖ ^2 := by
  have hx : HasDerivAt (fun x => xy x z.im) 1 z.re := by
    simpa [xy] using (hasDerivAt_id' z.re).ofReal_comp.add_const ((z.im:ℂ)*Complex.I)
  have hy : HasDerivAt (fun y => xy z.re y) Complex.I z.im := by
    simpa [xy] using (((hasDerivAt_id' z.im).ofReal_comp.mul_const Complex.I).const_add (z.re:ℂ))
  have hd' : HasFDerivAt v (fderiv ℝ v z) (xy z.re z.im) := by
    rw [to_plane];exact hd.hasFDerivAt
  have hdx : deriv (fun x => planeOf v x z.im) z.re = (fderiv ℝ v z) 1 :=
    (hd'.comp_hasDerivAt (f := fun x => xy x z.im) z.re hx).deriv
  have hdy : deriv (planeOf v z.re) z.im = (fderiv ℝ v z) Complex.I :=
    (hd'.comp_hasDerivAt _ hy).deriv
  unfold dotGrad
  rw [hdx,hdy,← inner_gradient_left,← inner_gradient_left,Complex.sq_norm,Complex.normSq_apply]
  simp [-inner_gradient_left]

lemma ball_pairing (hv : LipschitzWith L v) (R : ℝ) :
    pairing (planeOf v) (planeOf v) R = energyBall v R := by
  have hm : MeasurableSet (disk R) := by
    exact (isOpen_lt (show Continuous (fun z : ℝ × ℝ => ‖xy z.1 z.2‖) by
      unfold xy; fun_prop) continuous_const).measurableSet
  have hs : ∀ᵐ z : ℂ, ‖z‖ ≠ R := by
    rw [ae_iff]
    simpa only [ne_eq,not_not,Metric.sphere,dist_zero_right] using
      Measure.addHaar_sphere volume (0:ℂ) R
  rw [pairing, energyBall,← integral_indicator hm, ← integral_indicator measurableSet_closedBall]
  change (∫ p : ℝ × ℝ, (disk R).indicator (dotGrad (planeOf v) (planeOf v)) p) = _
  rw [← Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [hv.ae_differentiableAt (μ := volume),hs] with z hz hR
  simp only [Complex.measurableEquivRealProd_apply,indicator,disk,mem_ofPred_eq,
    to_plane,mem_closedBall,dist_zero_right,pairing_grad hz,lt_iff_le_and_ne,ne_eq,hR,not_false_eq_true,and_true]

lemma residual_total (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (hs : StarInput (profile q r) p) (ht : Regularity (profile q r) p) :
    (∫ z, residual (profile q r) p z ∂plane) - (∫ x, projected (profile q r) p x) ≤ 0 := by
  have hc := cancellation (deficit (profile q r) p) (deriv (deficit (profile q r) p))
    (density (deficit (profile q r) p)) (D p) (deriv (D p)) (density (D p))
    ht.smooth.choose ht.cont ht.left ht.right ht.costInt ht.projectedInt (by
      intro x hx
      obtain ⟨h₁,h₂,h₃,h₄⟩ := ht.smooth.choose_spec x hx
      exact ⟨h₁.hasDerivAt,h₂.hasDerivAt,h₃.hasDerivAt,h₄.hasDerivAt⟩)
  rw [← hc]
  refine sub_le_sub ?_ le_rfl
  rw [integral_prod _ ht.areaInt]
  apply integral_mono_ae ht.areaInt.integral_prod_left ht.costInt
  filter_upwards [ht.slice] with x hx
  obtain ⟨h,h₀⟩ := hx
  have hf := h.finite
  have hm := h.mass.trans h₀
  simp_rw [slice_formula hn hr x _ h]
  rw [← hm]
  exact vertical_bound _ _ _ (hinge_prod hr hs x) (Eventually.of_forall (hinge_bound hn hr hs x))

structure UpperPlanar (g : Field2) (p : ℝ) : Prop where
  balance : ∃ flux : ℝ → ℝ, Tendsto flux atTop (𝓝 0) ∧ ∀ᶠ R in atTop,
    pairing (trial g p) (trial g p) R - pairing (U p) (U p) R =
      (∫ z in disk R, residual g p z ∂plane) - (∫ x, projected g p x) + flux R
  slit : Tendsto (fun R => pairing (U p) (U p) R - referenceEnergy (ratio p) R) atTop (𝓝 0)

lemma trial_energy_bound (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (hs : StarInput (profile q r) p) (ht : Regularity (profile q r) p)
    (he : UpperPlanar (profile q r) p)
    (hl : LipschitzWith L (trialC q r p)) (hd : 0 < d) :
    ∀ᶠ T in atTop, energyBall (trialC q r p) T ≤ 2*π*(log T - log (ratio p) + d) := by
  obtain ⟨flux,hf,hb⟩ := he.balance
  have hu := (((exhaust ht.areaInt).sub_const (∫ x, projected (profile q r) p x)).add hf).add he.slit
  simp only [add_zero] at hu
  have hh := hu.eventually_lt_const
    ((residual_total hn hr hs ht).trans_lt (show 0 < 2 * π * d by positivity))
  have htrial (R : ℝ) : pairing (trial (profile q r) p) (trial (profile q r) p) R =
      energyBall (trialC q r p) R := by
    have hu : planeOf (trialC q r p) = trial (profile q r) p := by
      ext x y; simp [planeOf,trialC,trial,profile]
    rw [← hu,ball_pairing hl]
  filter_upwards [hh,hb] with T ht' hT
  rw [htrial] at hT
  unfold referenceEnergy at ht'
  linarith

theorem trial_side_bound (hm : q.Monic) (hn : q.natDegree ≠ 0)
    (hr : 0 < r) (hw : ‖w‖ = r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile (pulled q o w) r) p)
    (ht : Regularity (profile (pulled q o w) r) p)
    (he : UpperPlanar (profile (pulled q o w) r) p)
    (hl : LipschitzWith L (trialC (pulled q o w) r p)) :
    cap (side q r o w p) ≤ r * ratio p := by
  have hw' : 0 < ‖w‖ := hw.symm ▸ hr
  have hw0 := norm_pos_iff.mp hw'
  have ha : 0 < ratio p := by unfold ratio;linarith
  refine le_trans (cap_upper_trial (side_compact hn r o w p) o w hw' ha ?_) (by rw [hw])
  intro d hd
  let v := trialC (pulled q o w) r p
  let P := fun z : ℂ => log ‖z‖ - log (ratio p) - d ≤ v z
  have hb : IsBounded {z | P z}ᶜ := by
    rw [isBounded_def, compl_compl]
    exact trial_lower_at_infinity hm hn hr o hw hp hp' hd
  obtain ⟨B,hB⟩ := hb.exists_norm_le
  have hpn : (pulled q o w).natDegree ≠ 0 := by rwa [pulled_degree hw0]
  refine ⟨L, v, B+1, hl, ?_, ?_, (trial_energy_bound hpn hr hs ht he hl hd).frequently⟩
  · intro z hz
    have hx : ((z-o)/w).re ≤ p := hz.2
    have hz' := (pulled_body (q:=q) (r:=r) (z:=z) (o:=o) hw0).mpr hz.1
    unfold v trialC
    rw [green_zero hz',transplant_zero hp hx]
    exact hd.le
  · intro z hz
    by_contra ht'
    exact (hB z ht').not_gt (by linarith)

#print axioms trial_side_bound
end Split509
