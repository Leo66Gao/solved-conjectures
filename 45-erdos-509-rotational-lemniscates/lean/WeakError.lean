import WeakAdjoint
import WeakExhaust
import RegPositive
import WeakMollifier
import GraphPull

open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

variable {q : ℂ[X]} {r p : ℝ} {χ f g k : Test} {δ K C S : ℝ}

lemma dx_neg (f : Test) : dx (-f) = -dx f := by
  ext u;rw [dx,fderiv_neg];rfl

lemma ds_neg (f : Test) : ds (-f) = -ds f := by
  ext u;rw [ds,fderiv_neg];rfl

lemma prod_dx (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    dx (f*g) = f * dx g + g * dx f :=
  funext fun _ => Chart.dx_mul (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)

lemma prod_ds (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ds (f*g) = f * ds g + g * ds f :=
  funext fun _ => Chart.ds_mul (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)

lemma sum_dx (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    dx (f+g) = dx f + dx g :=
  funext fun _ => Chart.dx_sum (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)

def act (p : ℝ) (f : Test) : Test := fun u => Chart.A p u * ds (ds f) u -
    Chart.L p u * dx (ds f) u + Chart.M p u * dx (dx f) u

/-- Error terms where one or both derivatives hit the cutoff. -/
def err (p : ℝ) (χ f : Test) : Test := fun u =>
    Chart.A p u * (ds (ds χ) u * f u + 2 * ds χ u * ds f u) -
    Chart.L p u * (dx (ds χ) u * f u + dx χ u * ds f u + ds χ u * dx f u) +
    Chart.M p u * (dx (dx χ) u * f u + 2 * dx χ u * dx f u)

lemma act_neg (p : ℝ) (f : Test) : act p (-f) = -act p f := by
  ext u; simp only [act,dx_neg,ds_neg,Pi.neg_apply];ring

lemma act_mul (p : ℝ) (hc : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) (u : Pt) :
    act p (χ*f) u = χ u * act p f u + err p χ f u := by
  have hs₁ : ContDiff ℝ ∞ (χ * ds f) := hc.mul (ds_inf hf)
  have hs₂ : ContDiff ℝ ∞ (f * ds χ) := hf.mul (ds_inf hc)
  have hx₁ : ContDiff ℝ ∞ (χ * dx f) := hc.mul (dx_inf hf)
  have hx₂ : ContDiff ℝ ∞ (f * dx χ) := hf.mul (dx_inf hc)
  rw [act,prod_ds hc hf,prod_dx hc hf,
    ds_sum hs₁ hs₂,
    sum_dx hs₁ hs₂,
    sum_dx hx₁ hx₂,
    prod_ds hc (ds_inf hf),prod_ds hf (ds_inf hc),prod_dx hc (ds_inf hf),
    prod_dx hf (ds_inf hc),prod_dx hc (dx_inf hf),prod_dx hf (dx_inf hc)]
  simp only [act,err,Pi.add_apply,Pi.mul_apply]
  ring

lemma act_int (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) (hp0 : (p,0) ∉ tsupport f) :
    Integrable (act p f) upperVolume :=
  Chart.action_int hp hp' (hf.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hk hp0

lemma Exhaust.action (he : Exhaust p K C S χ) (hb : Balanced q r)
    (hp : -2 < p) (hp' : p < 2) (hs : StarInput (profile q r) p) (hk : Kernel k δ) :
    Integrable (act p (χ * Phi q r p k)) upperVolume ∧
    (∫u, act p (χ * Phi q r p k) u ∂upperVolume) ≤ 0 := by
  have hf := hk.Phi_smooth hb p
  let f := χ * Phi q r p k
  have hc : ContDiff ℝ ∞ f := he.smooth.mul hf
  have hh : HasCompactSupport f := he.compact.mul_right
  have hp0 : (p,0) ∉ tsupport f := fun h => he.pole (tsupport_mul_subset_left h)
  have hn : ∀u, 0 ≤ (-f) u := fun u => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (he.nonneg u) (hk.Phi_nonpos hb hs u))
  have hz : ∀x, ds (-f) (x,0)=0 := by
    intro x
    have hu := ((hk.Phi_parity q r p).ds (hf.differentiable (by simp))).zero x
    rw [ds_neg,Pi.neg_apply]
    unfold f
    rw [prod_ds he.smooth hf,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,he.edge,hu]
    ring
  have hpos : 0 ≤ ∫u, act p (-f) u ∂upperVolume :=
    Chart.positive hp hp' (hc.neg.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
      hh.neg (by simpa using hp0) hn hz
  rw [act_neg,integral_neg',neg_nonneg] at hpos
  exact ⟨act_int hp hp' hc hh hp0,hpos⟩


lemma inte_comp (hf : Integrable f) (hk : HasCompactSupport f) (hg : Continuous g) :
    Integrable (fun u => f u * g u) upperVolume := by
  apply int_upper
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport f)
  · exact hf.integrableOn.mul_continuousOn hg.continuousOn hk.isCompact
  intro u hu
  rw [image_eq_zero_of_notMem_tsupport hu,zero_mul]

lemma Exhaust.raw_upper (he : Exhaust p K C S χ) (hb : Balanced q r)
    (hp : -2 < p) (hp' : p < 2) (hs : StarInput (profile q r) p) (hk : Kernel k δ)
    {J : Test} (hJ : Integrable J upperVolume)
    (hj : ∀u : Pt, 0 < u.2 → |err p χ (Phi q r p k) u| ≤ J u) :
    (∫ z, pull (green q r) (smear k (cutA χ p)) (smear k (cutL χ p)) (smear k (cutM χ p)) z) -
    (∫ z, pull slitGreen (smear k (cutA χ p)) (smear k (cutL χ p)) (smear k (cutM χ p)) z) ≤
    ∫ u, J u ∂upperVolume := by
  have ht := cutRaw hp hp' he.smooth he.compact he.pole
  obtain ⟨hi,hn⟩ := he.action hb hp hp' hs hk
  rw [ht.adjoint hb p hk]
  have hf := hk.Phi_smooth hb p
  have ia := inte_comp ht.ia ht.ka (ds_inf (ds_inf hf)).continuous
  have il := inte_comp ht.il ht.kl (dx_inf (ds_inf hf)).continuous
  have im := inte_comp ht.im ht.km (dx_inf (dx_inf hf)).continuous
  refine le_trans (integral_mono_ae ((ia.sub il).add im) (hi.add hJ) ?_) ?_
  · filter_upwards [Chart.upper_pos] with u hu
    have h₀ : cutA χ p u = χ u * Chart.A p u := by simp [cutA,evenExt,abs_of_pos hu]
    have h₁ : cutL χ p u = χ u * Chart.L p u := by
      simp [cutL,oddExt,abs_of_pos hu,hu.ne',hu.not_gt]
    have h₂ : cutM χ p u = χ u * Chart.M p u := by simp [cutM,evenExt,abs_of_pos hu]
    simp only [Pi.add_apply,act_mul p he.smooth hf,h₀,h₁,h₂]
    have hh := (abs_le.mp (hj u hu)).1
    unfold act
    linarith
  rw [integral_add' hi hJ]
  exact add_le_of_nonpos_left hn


/-- Compactly cut actual graph energy is at most the integrated error bound,
provided the latter is uniform for all sufficiently narrow mollifiers. -/
theorem Exhaust.graph_upper (he : Exhaust p K C S χ) (hb : Balanced q r)
    (hp : -2 < p) (hp' : p < 2) (hs : StarInput (profile q r) p) {d : ℝ} (hd : 0 < d)
    {J : Test} (hJ : Integrable J upperVolume)
    (hj : ∀{k : Test} {δ : ℝ}, Kernel k δ → δ < d →
      ∀u : Pt, 0 < u.2 → |err p χ (Phi q r p k) u| ≤ J u) :
    (∫z,atGraph (green q r) χ z * ‖∇ (trialC q r p) z‖ ^2) -
    (∫z,atGraph slitGreen χ z * ‖∇ (refC p) z‖ ^2) ≤ ∫u,J u ∂upperVolume := by
  obtain ⟨k,δ,hk,hδ⟩ := kernel_sequence
  refine le_of_tendsto (graph_limit hb hp hp' hs he.smooth he.compact he.pole hk hδ) ?_
  filter_upwards [hδ.eventually (gt_mem_nhds hd)] with n hn
  exact he.raw_upper hb hp hp' hs (hk n) hJ (hj (hk n) hn)

end Weak
#print axioms Weak.Exhaust.graph_upper
end Split509
