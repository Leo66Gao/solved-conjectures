import WeakPrimitive
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

variable {B : Test} {n : ℕ}

def mask (n : ℕ) (B : Test) (u : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (((n:ℝ)+1)*u.2-1) * B u

lemma mask_flat (n : ℕ) (B : Test) : Flat (mask n B) := by
  refine ⟨((n:ℝ)+1)⁻¹, by positivity, ?_⟩
  intro u hu
  have hh : ((n:ℝ)+1)*u.2-1 ≤ 0 := by
    rw [sub_nonpos]
    have hn : 0 < (n:ℝ)+1 := by positivity
    exact (mul_le_mul_of_nonneg_left hu.le hn.le).trans (mul_inv_cancel₀ hn.ne').le
  rw [mask,smoothTransition.zero_of_nonpos hh,zero_mul]

lemma mask_smooth (n : ℕ) (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (mask n B) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact (hs.comp (f := fun u : ℝ × ℝ => ((n:ℝ)+1)*u.2-1) (by fun_prop)).mul hB

lemma mask_compact (n : ℕ) (hk : HasCompactSupport B) : HasCompactSupport (mask n B) :=
  HasCompactSupport.mul_left
    (f := fun u : ℝ × ℝ => Real.smoothTransition (((n:ℝ)+1)*u.2-1)) hk

lemma mask_bound (n : ℕ) (B : Test) (u : ℝ × ℝ) : ‖mask n B u‖ ≤ ‖B u‖ := by
  rw [mask,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

lemma mask_eventually (B : Test) (u : ℝ × ℝ) (hu : 0 < u.2) :
    ∀ᶠ n in atTop, mask n B u = B u := by
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)*u.2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hu
  filter_upwards [ht.eventually (eventually_ge_atTop 2)] with n hn
  change 2 ≤ ((n:ℝ)+1)*u.2 at hn
  rw [mask,Real.smoothTransition.one_of_one_le (by linarith),one_mul]

lemma dx_mask (n : ℕ) (hB : ContDiff ℝ ∞ B) : dx (mask n B) = mask n (dx B) := by
  ext ⟨x,s⟩
  exact (dx_eq ((mask_smooth n hB).differentiable (by simp)) x s).unique
    ((dx_eq (hB.differentiable (by simp)) x s).const_mul (Real.smoothTransition (((n:ℝ)+1)*s-1)))

lemma twice_eq (hB : ContDiff ℝ ∞ B) (x s : ℝ) :
    prim (prim B) (x,s) = ∫ t in (0:ℝ)..s, (s-t) * B (x,t) := by
  have hc : Continuous (fun t => B (x,t)) := hB.continuous.comp (by fun_prop)
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t => s-t) (v := fun t => prim B (x,t)) (u' := fun _ => -1)
    (fun t _ => (hasDerivAt_id' t).const_sub s)
    (fun t _ => by
      have hh := ds_eq ((prim_smooth hB).differentiable (by simp)) x t
      rw [ds_prim hB] at hh
      exact hh)
    (intervalIntegrable_const) (hc.intervalIntegrable 0 s)
  simpa [prim] using he.symm

lemma mask_integral (hB : ContDiff ℝ ∞ B) {w : ℝ → ℝ} (hw : Continuous w)
    (x s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun n => ∫ t in (0:ℝ)..s, w t * mask n B (x,t)) atTop
      (𝓝 (∫ t in (0:ℝ)..s, w t * B (x,t))) := by
  simp only [intervalIntegral.integral_of_le hs]
  have hc : Continuous (fun t => w t * B (x,t)) := hw.mul (hB.continuous.comp (by fun_prop))
  refine tendsto_integral_of_dominated_convergence (fun t => ‖w t * B (x,t)‖)
    (fun n => (hw.mul ((mask_smooth n hB).continuous.comp
      (show Continuous (fun t => (x,t)) by fun_prop))).aestronglyMeasurable)
    ((hc.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self) ?_ ?_
  · intro n
    filter_upwards with t
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (mask_bound _ _ _) (norm_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact tendsto_const_nhds.congr' ((mask_eventually B (x,t) ht.1).mono fun _ he => congrArg (w t * ·) he.symm)

lemma mask_prim_lim (hB : ContDiff ℝ ∞ B) (u : ℝ × ℝ) (hu : 0 ≤ u.2) :
    Tendsto (fun n => prim (mask n B) u) atTop (𝓝 (prim B u)) := by
  simpa only [prim,one_mul] using mask_integral hB (w := fun _ => 1) continuous_const u.1 u.2 hu

lemma mask_twice_lim (hB : ContDiff ℝ ∞ B) (u : ℝ × ℝ) (hu : 0 ≤ u.2) :
    Tendsto (fun n => prim (prim (mask n B)) u) atTop (𝓝 (prim (prim B) u)) := by
  rcases u with ⟨x,s⟩
  simp only [twice_eq hB,twice_eq (mask_smooth _ hB)]
  exact mask_integral hB (w := fun t => s-t) (by fun_prop) x s hu

end Weak
#print axioms Weak.mask_twice_lim
end Split509
