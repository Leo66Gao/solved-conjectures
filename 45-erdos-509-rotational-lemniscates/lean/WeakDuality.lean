import WeakCurl
import HDuality
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

variable {q : ℂ[X]} {r p : ℝ} {A L M : Test}

def weight (q : ℂ[X]) (r p : ℝ) (u : ℝ × ℝ) : ℝ := H (profile q r) p u.1 u.2

lemma weight_cont (hb : Balanced q r) (p : ℝ) : Continuous (weight q r p) := by
  obtain ⟨B,_,h⟩ := hb.base
  have hc : Continuous (fun u : ℝ × ℝ => ∫ t, clippedDiff (profile q r) u.1 u.2 t) := by
    refine continuous_of_dominated (F := fun u : ℝ × ℝ => clippedDiff (profile q r) u.1 u.2)
      (fun u => (hb.clipped_int u.1 u.2).aestronglyMeasurable) ?_
      (integrable_inv_one_add_sq.const_mul B) ?_
    · intro u
      filter_upwards with t
      exact (abs_max_sub_max_le_abs _ _ _).trans (h u.1 t)
    filter_upwards with t
    have hg : Continuous (fun u : ℝ × ℝ => profile q r u.1 t) :=
      (green_continuous q hb.radius).comp (show Continuous (fun w : ℝ × ℝ => xy w.1 t) by unfold xy; fun_prop)
    have hG : Continuous (fun u : ℝ × ℝ => G u.1 t) :=
      slit_continuous.comp (show Continuous (fun w : ℝ × ℝ => xy w.1 t) by unfold xy; fun_prop)
    unfold clippedDiff
    exact (hg.max continuous_snd).sub (hG.max continuous_snd)
  have he : weight q r p = fun u : ℝ × ℝ =>
      (∫ t, clippedDiff (profile q r) u.1 u.2 t) - W (profile q r) p := by
    ext u
    rw [hb.clipped_exact p,add_sub_cancel_right]
    rfl
  rw [he];exact hc.sub continuous_const

theorem TensorTest.duality (ht : TensorTest A L M) (hb : Balanced q r) (p : ℝ)
    (ha : ∀ x, ds A (x,0)=0) (hl : ∀ x, L (x,0)=0) :
    (∫ z, pull (green q r) A L M z) - (∫ z, pull slitGreen A L M z) =
      ∫ u, weight q r p u * curl A L M u ∂upperVolume := by
  have hk : HasCompactSupport (ds (ds (scalar A L M))) := ht.second.symm ▸ ht.curl_compact
  have hC : Integrable (curl A L M) upperVolume :=
    ht.curl_smooth.continuous.integrable_of_hasCompactSupport ht.curl_compact
  have hi : Integrable (fun u => weight q r p u * curl A L M u) upperVolume :=
    ((weight_cont hb p).mul ht.curl_smooth.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := weight q r p) ht.curl_compact)
  have hi' := hC.const_mul (W (profile q r) p)
  rw [ht.balance hb,diff,hb.H_duality p ht.smooth ht.horiz hk (ht.edge ha hl),ht.second]
  have hh : Integrable (fun u => (weight q r p u + W (profile q r) p) * curl A L M u) upperVolume := by
    simp only [add_mul]; exact hi.add hi'
  have he := integral_prod _ hh
  change (∫ x, ∫ s in Ici 0, (weight q r p (x,s) + W (profile q r) p) * curl A L M (x,s)) = _
  rw [← he]
  simp only [add_mul]
  rw [integral_add hi hi',integral_const_mul,ht.curl_zero ha hl,mul_zero,add_zero]

end Weak
#print axioms Weak.TensorTest.duality
end Split509
