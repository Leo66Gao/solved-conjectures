import Normalized
import LocalTrial
import RegLower
import LocalTransfer
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped Gradient NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}
variable {E E₁ E₂ : Set ℂ} {f : ℂ → ℝ} {z : ℂ}


theorem Balanced.trial_local (h : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) : LocallyLipschitz (trialC q r p) := by
  apply trial_local_from_lower h hp hp' hs
  intro x s _ _ hx
  obtain ⟨f,hf,he⟩ := F_lower_extension hp hp' hx s
  exact ⟨f,hf.of_le (by simp),he⟩

lemma local_grad_sq_integrable (hf : LocallyLipschitz f) (T : ℝ) :
    IntegrableOn (fun z : ℂ => ‖∇ f z‖ ^ 2) (closedBall 0 T) := by
  obtain ⟨L,hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:ℂ) (T+1))
  obtain ⟨v,hv,heq⟩ := hL.extend_real
  apply Integrable.congr (grad_sq_integrable hv T)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
  have he : f =ᶠ[𝓝 z] v := by
    have hh := closedBall_subset_ball (show T < T+1 by linarith) hz
    filter_upwards [isOpen_ball.mem_nhds hh] with w hw
    exact heq (ball_subset_closedBall hw)
  rw [he.gradient_eq]

lemma Balanced.green_int (hb : Balanced q r) (T : ℝ) :
    IntegrableOn (fun z : ℂ => ‖∇ (green q r) z‖ ^ 2) (closedBall 0 T) :=
  local_grad_sq_integrable (green_local_lipschitz q hb.radius) T

lemma slit_int (T : ℝ) : IntegrableOn (fun z : ℂ => ‖∇ slitGreen z‖ ^ 2) (closedBall 0 T) := by
  have hp : (-2:ℝ) < 2 := by norm_num
  have he : refC 2 = slitGreen := by
    funext z
    norm_num [refC,scaleOut,ratio,midpoint]
  have hs : preDisk 2 (T+1) ⊆ ann (max 1 (T+2)) := by
    intro w hw
    refine ⟨hw.1, le_max_of_le_right ?_⟩
    have hu := hw.2
    norm_num [jouk,ratio,midpoint] at hu
    have hv := norm_le_norm_add_norm_sub (w+w⁻¹) w
    simp [norm_inv] at hv
    linarith [inv_le_one_of_one_le₀ hw.1.le]
  rw [← he]
  apply IntegrableOn.mono_set _ (closedBall_subset_ball (show T < T+1 by linarith))
  apply IntegrableOn.congr_set_ae _ (preDisk_image hp _).symm
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (preDisk_meas _ _)
    (f' := fun w => jac (dj 2 w)) (fun w hw => (jouk_deriv 2 hw.1).hasFDerivWithinAt)
    ((jouk_inj hp).mono (by intro w hw;exact hw.1))]
  apply Integrable.congr ((ann_int (le_max_left 1 (T+2))).mono_set hs)
  filter_upwards [ae_restrict_mem (preDisk_meas 2 (T+1))] with w hw
  exact (jouk_energy hp hw.1).symm
#print axioms Balanced.trial_local
#print axioms Balanced.green_int
#print axioms slit_int
end Split509
