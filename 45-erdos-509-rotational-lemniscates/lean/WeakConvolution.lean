import WeakParity
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

/-- Mollification with the smooth kernel on the right, for differentiation. -/
def smear (k f : Test) : Test := convolution f k (ContinuousLinearMap.mul ℝ ℝ) volume

lemma smear_eq (k f : Test) (u : Pt) : smear k f u = ∫ v, f v * k (u-v) := rfl

variable {k f g : Test} {a : ℝ}

lemma smear_smooth (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (hf : LocallyIntegrable f) :
    ContDiff ℝ ∞ (smear k f) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf hk

lemma smear_compact (hk : HasCompactSupport k) (hf : HasCompactSupport f) :
    HasCompactSupport (smear k f) :=
  hf.convolution (ContinuousLinearMap.mul ℝ ℝ) hk

lemma smear_diff (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (hf : LocallyIntegrable f)
    (e : Pt) : (fun u => fderiv ℝ (smear k f) u e) =
      smear (fun z => fderiv ℝ k z e) f := by
  ext u
  have hh : ContDiff ℝ 1 k := hk.of_le (by simp)
  have he := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf hh u
  have hi := (hc.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℝ).precompR Pt) hf
    (contDiff_one_iff_fderiv.mp hh).2 u
  rw [smear,he.fderiv,convolution,ContinuousLinearMap.integral_apply hi]
  rfl

lemma smear_x (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (hf : LocallyIntegrable f) :
    dx (smear k f) = smear (dx k) f := smear_diff hk hc hf (1,0)

lemma smear_s (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (hf : LocallyIntegrable f) :
    ds (smear k f) = smear (ds k) f := smear_diff hk hc hf (0,1)

lemma smear_parity (hk : Parity k 1) (hf : Parity f a) : Parity (smear k f) a := by
  intro u
  rw [smear_eq,← integral_reflect (fun v => f v * k (reflect u - v)),smear_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  have he : reflect u - reflect v = reflect (u-v) := by
    ext <;> simp [reflect]
    ring
  rw [he,hk,hf,one_mul,mul_assoc]

lemma smear_adj (hk : Continuous k) (hc : HasCompactSupport k) (he : ∀ u, k (-u) = k u)
    (hf : Integrable f) (hg : Continuous g) {C : ℝ} (hb : ∀ u, ‖g u‖ ≤ C) :
    (∫ u, g u * smear k f u) = ∫ v, f v * smear k g v := by
  have hi : Integrable (fun z : Pt × Pt => f z.2 * k (z.1-z.2)) (volume.prod volume) :=
    hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (hk.integrable_of_hasCompactSupport hc)
  have hI : Integrable (Function.uncurry (fun u v => g u * (f v * k (u-v))))
      (volume.prod volume) :=
    hi.bdd_mul (hg.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hb z.1)
  simp only [smear_eq,← integral_const_mul]
  rw [integral_integral_swap hI]
  refine integral_congr_ae (Eventually.of_forall fun v =>
    integral_congr_ae (Eventually.of_forall fun u => ?_))
  dsimp only
  rw [← he (u-v),neg_sub]
  ring

lemma invert_diff (hk : ContDiff ℝ ∞ k) (he : ∀ u, k (-u) = a * k u) (e u : Pt) :
    fderiv ℝ k (-u) e = (-a) * fderiv ℝ k u e := by
  have hd := hk.differentiable (by simp)
  have hi : HasFDerivAt (fun v : Pt => k (-v)) ((fderiv ℝ k (-u)).comp
      (-(ContinuousLinearMap.id ℝ Pt))) u :=
    (hd (-u)).hasFDerivAt.comp u (hasFDerivAt_id u).neg
  have hh : HasFDerivAt (fun v : Pt => a * k v) (a • (fderiv ℝ k u)) u :=
    (hd u).hasFDerivAt.const_smul a
  rw [show (fun v : Pt => k (-v)) = _ from funext he] at hi
  have h := congrArg (fun T : Pt →L[ℝ] ℝ => T e) (hi.unique hh)
  simp at h
  linarith

lemma invert_even_twice (hk : ContDiff ℝ ∞ k) (he : ∀ u, k (-u) = k u) (e d u : Pt) :
    fderiv ℝ (fun z => fderiv ℝ k z e) (-u) d = fderiv ℝ (fun z => fderiv ℝ k z e) u d := by
  have h1 : ContDiff ℝ ∞ (fun z => fderiv ℝ k z e) :=
    (hk.fderiv_right (by simp : (∞:WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const
  have ht : ∀ u, k (-u) = 1 * k u := fun u => by rw [he,one_mul]
  simpa only [neg_neg,one_mul] using invert_diff h1 (invert_diff hk ht e) d u

end Weak
#print axioms Weak.smear_adj
#print axioms Weak.smear_diff
end Split509
