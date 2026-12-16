import StarMean
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

def dev (q : ℂ[X]) (r x s v : ℝ) :=
  ((∫ θ in -π..π, angular (profile q r) x s v θ) - 2*π*profile q r x v) -
  ((∫ θ in -π..π, angular G x s v θ) - 2*π*G x v)

lemma Balanced.dev_cont (h : Balanced q r) (x s : ℝ) : Continuous (dev q r x s) :=
  ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (angular_cont (profile_growth h.degree h.radius) x s) (-π) π).sub
      (continuous_const.mul (prof_cont h.radius q x))).sub
  ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (angular_cont G_growth x s) (-π) π).sub (continuous_const.mul (G_cont x)))

lemma dev_eq (h : Balanced q r) (x s v : ℝ) :
    dev q r x s v = (∫ θ in (0:ℝ)..π, drift (profile q r) ∅ ∅ x s v θ +
      drift (profile q r) ∅ ∅ x s v (-θ)) - 2*π*(profile q r x v - G x v) := by
  have hg := profile_growth h.degree h.radius
  rw [drift_pair hg,dev]
  have he : drift (profile q r) ∅ ∅ x s v = fun θ =>
      angular (profile q r) x s v θ - angular G x s v θ := by
    funext θ
    simp [drift,moved,masked,angular]
  rw [he, intervalIntegral.integral_sub (angular_int hg x s v) (angular_int G_growth x s v)]
  ring

def projectedAvg (f : ℝ → ℝ) (x s : ℝ) := ∫ θ in (0:ℝ)..π, f (x+s*cos θ)

theorem Balanced.dev_int (h : Balanced q r) (x s : ℝ) :
    Integrable (dev q r x s) ∧ (∫ v, dev q r x s v) =
      2*projectedAvg (W (profile q r)) x s - 2*π*W (profile q r) x := by
  have : IsFiniteMeasure semis := ⟨by simp [semis]⟩
  let g := profile q r
  let D := drift g ∅ ∅ x s
  let A (v θ : ℝ) := D v θ + D v (-θ)
  have hi : Integrable (Function.uncurry A) (volume.prod semis) :=
    (h.drift_int continuous_id isCompact_empty isCompact_empty x s).add
      (h.drift_int continuous_neg isCompact_empty isCompact_empty x s)
  have he (θ : ℝ) : (∫ v, D v θ) = W g (x+s*cos θ) := by
    have hh := moved_integral (prof_cont h.radius q (x+s*cos θ))
      (h.integrable (x+s*cos θ)) isCompact_empty isCompact_empty (s*sin θ)
    apply hh.2.trans
    have hu := (signed_integral (prof_cont h.radius q (x+s*cos θ))
      (h.integrable (x+s*cos θ)) isCompact_empty isCompact_empty).2
    simpa [g] using hu
  have hA (θ : ℝ) : (∫ v, A v θ) = 2*W g (x+s*cos θ) := by
    have hd (θ : ℝ) : Integrable (fun v => D v θ) := (moved_integral
      (prof_cont h.radius q (x+s*cos θ)) (h.integrable (x+s*cos θ))
      isCompact_empty isCompact_empty _).1
    unfold A
    rw [integral_add (hd θ) (hd (-θ)),he,he,cos_neg,two_mul]
  have heq : dev q r x s = fun v => (∫ θ, A v θ ∂semis) - 2*π*(g x v - G x v) := by
    funext v
    rw [dev_eq h,intervalIntegral.integral_of_le pi_pos.le]
    rfl
  rw [heq]
  have hI : Integrable (fun v => ∫ θ, A v θ ∂semis) := hi.integral_prod_left
  refine ⟨hI.sub ((h.integrable x).const_mul (2*π)),?_⟩
  erw [integral_sub hI ((h.integrable x).const_mul (2*π)),integral_const_mul,
    integral_integral_swap hi]
  simp_rw [hA,integral_const_mul,projectedAvg,intervalIntegral.integral_of_le pi_pos.le]
  rfl

lemma outer_mean (h : s+2 < x) (hs : 0 < s) (v : ℝ) :
    circleAverage slitGreen (xy x v) s = G x v := by
  apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
  intro u hu
  apply slit_harmonic
  intro hm
  have ht := Complex.abs_re_le_norm (xy x v-u)
  rw [Complex.sub_re,xy_re] at ht
  rw [mem_closedBall,dist_comm,dist_eq_norm,abs_of_pos hs] at hu
  linarith [le_abs_self (x-u.re),le_abs_self u.re,hm.2]

lemma Balanced.dev_nn (h : Balanced q r) (hs : 0 < s)
    (ht : circleAverage slitGreen (xy x v) s = G x v) :
    0 ≤ dev q r x s v := by
  rw [dev_eq h]
  apply sub_nonneg.mpr
  simpa only [signedLine,masked,indicator_empty,Pi.zero_apply,add_zero,sub_zero]
    using drift_lower (I:=∅) h hs (fun _ => ht) ∅

lemma Balanced.outer_subavg (h : Balanced q r) (hs : 0 < s) (ht : s+2 < x) :
    π*W (profile q r) x ≤ projectedAvg (W (profile q r)) x s := by
  have he : 0 ≤ ∫ v, dev q r x s v := integral_nonneg (fun v => h.dev_nn hs (outer_mean ht hs v))
  linarith [(h.dev_int x s).2]

theorem Balanced.boundary_strict (h : Balanced q r) (hs : 0 < s) (ht : s+2 < x)
    (hz : xy x v ∈ body q r) (hu : xy (x+s) v ∉ body q r) :
    π*W (profile q r) x < projectedAvg (W (profile q r)) x s := by
  have hc : 0 < ∫ θ in -π..π, angular (profile q r) x s v θ := by
    refine intervalIntegral.integral_pos (by linarith [pi_pos])
      (angular_single (profile_growth h.degree h.radius) x s v).continuousOn
      (fun _ _ => prof_nn h.degree h.radius _ _) ⟨0,⟨by linarith [pi_pos],pi_pos.le⟩,?_⟩
    simpa [angular,profile] using green_pos h.degree h.radius hu
  have hd : 0 < dev q r x s v := by
    have hg : (∫ θ in -π..π, angular G x s v θ) = 2*π*G x v :=
      (angular_avg slitGreen x s v).trans (congrArg (fun w => 2*π*w) (outer_mean ht hs v))
    rw [dev,hg,show profile q r x v = 0 from green_zero hz]
    linarith
  have he := integral_pos_of_integrable_nonneg_nonzero (h.dev_cont x s) (h.dev_int x s).1
    (fun v => h.dev_nn hs (outer_mean ht hs v)) hd.ne'
  linarith [(h.dev_int x s).2]

#print axioms Balanced.boundary_strict
end Split509
