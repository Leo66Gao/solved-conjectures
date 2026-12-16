import WeakBalance
import RegIntegral
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
noncomputable section
namespace Split509

open scoped ContDiff

namespace Weak
variable {B : Test}

def prim (B : Test) (z : ℝ × ℝ) : ℝ := ∫ t in (0:ℝ)..z.2, B (z.1,t)

lemma prim_repr (B : Test) (z : ℝ × ℝ) :
    prim B z = z.2 * ∫ t in Icc (0:ℝ) 1, B (z.1, z.2*t) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simpa only [prim,smul_eq_mul,mul_zero,mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun t => B (z.1,t)) z.2).symm

lemma prim_smooth (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (prim B) := by
  rw [contDiff_iff_contDiffAt,show prim B = _ from funext (prim_repr B)]
  intro z
  exact contDiffAt_snd.mul (Chart.integral_smooth
    (f := fun u : (ℝ × ℝ) × ℝ => B (u.1.1,u.1.2*u.2)) isCompact_Icc
    (fun _ _ => hB.contDiffAt.comp _ (by fun_prop)))

lemma dx_inf (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (dx B) :=
  (hB.fderiv_right (by simp : (∞:WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const

lemma ds_inf (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (ds B) :=
  (hB.fderiv_right (by simp : (∞:WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const

lemma ds_eq (hB : Differentiable ℝ B) (x s : ℝ) :
    HasDerivAt (fun t => B (x,t)) (ds B (x,s)) s := by
  exact (hB _).hasFDerivAt.comp_hasDerivAt (f := fun t => (x,t)) _
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' s))

lemma dx_eq (hB : Differentiable ℝ B) (x s : ℝ) :
    HasDerivAt (fun t => B (t,s)) (dx B (x,s)) x := by
  exact (hB _).hasFDerivAt.comp_hasDerivAt (f := fun t => (t,s)) _
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ _))

lemma ds_prim (hB : ContDiff ℝ ∞ B) : ds (prim B) = B := by
  ext ⟨x,s⟩
  have hc : Continuous (fun t : ℝ => B (x,t)) := hB.continuous.comp (by fun_prop)
  exact (ds_eq ((prim_smooth hB).differentiable (by simp)) x s).unique
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt)

lemma dx_prim (hB : ContDiff ℝ ∞ B) : dx (prim B) = prim (dx B) := by
  ext ⟨x,s⟩
  have he : ds (dx (prim B)) = dx B := by
    rw [← dxds ((prim_smooth hB).of_le (by exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))),ds_prim hB]
  have hc : Continuous (fun t : ℝ => dx B (x,t)) := (dx_inf hB).continuous.comp (by fun_prop)
  have he' : dx (prim B) (x,0) = 0 := by
    exact (dx_eq ((prim_smooth hB).differentiable (by simp)) x 0).unique
      (by simpa [prim] using hasDerivAt_const x (0:ℝ))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => dx (prim B) (x,t)) (fun t _ => by
      have hh := ds_eq ((dx_inf (prim_smooth hB)).differentiable (by simp)) x t
      rw [he] at hh
      exact hh) (hc.intervalIntegrable 0 s)
  rw [he',sub_zero] at hi
  exact hi.symm

lemma prim_zero {z : ℝ × ℝ}
    (h : ∀ t ∈ uIcc (0:ℝ) z.2, B (z.1,t) = 0) : prim B z = 0 := by
  rw [prim,intervalIntegral.integral_congr (g := fun _ => 0) h]; simp

lemma Horiz.prim (h : Horiz B) : Horiz (prim B) := by
  obtain ⟨X,hX⟩ := h
  exact ⟨X,fun z hz => prim_zero (fun t _ => hX (z.1,t) hz)⟩

lemma Flat.prim (h : Flat B) : Flat (prim B) := by
  obtain ⟨ε,hε,he⟩ := h
  refine ⟨ε,hε,fun z hz => prim_zero (fun t ht => he (z.1,t) ?_)⟩
  exact lt_of_le_of_lt ht.2 (max_lt hε hz)

lemma compact_horiz (h : HasCompactSupport B) : Horiz B := by
  obtain ⟨X,hX⟩ := h.isCompact.isBounded.exists_norm_le
  refine ⟨X,?_⟩
  intro u hu
  by_contra hn
  have hl := hX u (subset_tsupport _ hn)
  rw [Prod.norm_def,Real.norm_eq_abs] at hl
  exact hu.not_ge ((le_max_left _ _).trans hl)

lemma compact_bound (h : HasCompactSupport B) (hc : Continuous B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖B z‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro z
  by_cases hz : B z = 0
  · simp [hz]
  exact (hC z (subset_tsupport _ hz)).trans (le_abs_self _)

lemma compact_dx (h : HasCompactSupport B) : HasCompactSupport (dx B) := by
  refine HasCompactSupport.of_support_subset_isCompact h.isCompact ?_
  intro u hu
  by_contra hn
  apply hu;rw [dx,fderiv_of_notMem_tsupport ℝ hn];rfl

end Weak
#print axioms Weak.dx_prim
end Split509
