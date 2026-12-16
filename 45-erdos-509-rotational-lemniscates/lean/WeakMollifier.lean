import WeakAdjoint
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

/-- A separable normalized mollifier in the two coordinates, preserving
reflection across the axis as well as central inversion. -/
theorem exists_kernel {δ : ℝ} (hd : 0 < δ) : ∃ k : Test, Kernel k δ := by
  let f : ContDiffBump (0:ℝ) := ⟨δ/2,δ,half_pos hd,half_lt_self hd⟩
  let g : Test := fun u => f u.1 * f u.2
  have hf : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.contDiff
  have hg : ContDiff ℝ ∞ g :=
    (hf.comp contDiff_fst).mul (hf.comp contDiff_snd)
  have hz (u : Pt) (hu : δ ≤ ‖u‖) : g u = 0 := by
    rw [Prod.norm_def] at hu
    rcases le_max_iff.mp hu with h|h
    · have h' : f u.1 = 0 := f.zero_of_le_dist (by rw [dist_zero_right];exact h)
      simp [g,h']
    have h' : f u.2 = 0 := f.zero_of_le_dist (by rw [dist_zero_right];exact h)
    simp [g,h']
  have hc : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Pt) δ) ?_
    intro u hu
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun h => hu (hz _ h.le))
  have hn : 0 ≤ g := fun _ => mul_nonneg f.nonneg f.nonneg
  have h0 : f 0 = 1 := f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le)
  have hi : 0 < ∫u,g u := hg.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := 0) hc hn (by simp [g,h0])
  refine ⟨fun u => g u / ∫v,g v, hg.div_const _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [div_eq_mul_inv]
    exact HasCompactSupport.mul_right (f' := fun _ => (∫v,g v)⁻¹) hc
  · intro u; simp [reflect,g,f.neg]
  · intro u; simp [g,f.neg]
  · intro u; exact div_nonneg (hn _) hi.le
  · rw [integral_div,div_self hi.ne']
  · intro u hu; simp [hz u hu]

theorem kernel_sequence : ∃ k : ℕ → Test, ∃ δ : ℕ → ℝ,
    (∀n, Kernel (k n) (δ n)) ∧ Tendsto δ atTop (𝓝 0) := by
  choose k hk using (fun n : ℕ => exists_kernel (show 0 < 1 / ((n:ℝ)+1) by positivity))
  exact ⟨k,_,hk,tendsto_one_div_add_atTop_nhds_zero_nat⟩

end Weak
#print axioms Weak.kernel_sequence
end Split509
