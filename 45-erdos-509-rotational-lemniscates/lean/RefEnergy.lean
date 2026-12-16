import LocalEnergy
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped Gradient NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}
variable {E E₁ E₂ : Set ℂ} {f : ℂ → ℝ} {z : ℂ}



variable {w : ℂ}
lemma preDisk_bound (hp : -2 < p) (hp' : p < 2) (T : ℝ) :
    preDisk p T ⊆ ann (max 1 ((T+4)/ratio p)) := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  intro w hw
  refine ⟨hw.1, le_max_of_le_right ((le_div_iff₀ ha).mpr ?_)⟩
  linarith [hw.2,(abs_le.mp (outer_radius hp hp' hw.1)).1]

lemma ref_int (hp : -2 < p) (hp' : p < 2) (T : ℝ) :
    IntegrableOn (fun z : ℂ => ‖∇ (refC p) z‖ ^ 2) (closedBall 0 T) := by
  apply IntegrableOn.mono_set _ (closedBall_subset_ball (show T < T+1 by linarith))
  apply IntegrableOn.congr_set_ae _ (preDisk_image hp _).symm
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (preDisk_meas _ _)
    (f' := fun w => jac (dj p w)) (fun w hw => (jouk_deriv p hw.1).hasFDerivWithinAt)
    ((jouk_inj hp).mono (by intro w hw;exact hw.1))]
  apply Integrable.congr ((ann_int (le_max_left 1 _)).mono_set (preDisk_bound hp hp' (T+1)))
  filter_upwards [ae_restrict_mem (preDisk_meas p (T+1))] with w hw
  exact (jouk_energy hp hw.1).symm

lemma ref_energy_eq (hp : -2 < p) (R : ℝ) :
    pairing (U p) (U p) R = energyBall (refC p) R := by
  have hs : ∀ᵐ z : ℂ, ‖z‖ ≠ R := by
    rw [ae_iff]
    simpa only [ne_eq,not_not,Metric.sphere,dist_zero_right] using
      Measure.addHaar_sphere volume (0:ℂ) R
  have hi : jouk p '' preDisk p R =ᵐ[volume] closedBall 0 R := by
    refine (preDisk_image hp _).trans ?_
    filter_upwards [hs] with z hz
    change (z ∈ ball (0:ℂ) R) = (z ∈ closedBall (0:ℂ) R)
    simp [Metric.mem_ball, Metric.mem_closedBall, lt_iff_le_and_ne,hz]
  rw [ref_energy hp, energyBall, setIntegral_congr_set hi.symm,
    integral_image_eq_integral_abs_det_fderiv_smul volume (preDisk_meas _ _)
    (f' := fun w => jac (dj p w)) (fun w hw => (jouk_deriv p hw.1).hasFDerivWithinAt)
    ((jouk_inj hp).mono (by intro w hw;exact hw.1))]
  exact (setIntegral_congr_fun (preDisk_meas _ _) (fun w hw => jouk_energy hp hw.1)).symm

lemma local_energy_eq (hf : LocallyLipschitz f) (T : ℝ) :
    pairing (planeOf f) (planeOf f) T = energyBall f T := by
  obtain ⟨L,hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:ℂ) (T+1))
  obtain ⟨v,hv,heq⟩ := hL.extend_real
  rw [pairing_local (heq.mono (closedBall_subset_closedBall (show T ≤ T+1 by linarith))) hv]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z hz
  have he : f =ᶠ[𝓝 z] v := by
    have hh := closedBall_subset_ball (show T < T+1 by linarith) hz
    filter_upwards [isOpen_ball.mem_nhds hh] with w hw
    exact heq (ball_subset_closedBall hw)
  simp only [he.gradient_eq]
#print axioms ref_int
#print axioms ref_energy_eq
#print axioms local_energy_eq
end Split509
