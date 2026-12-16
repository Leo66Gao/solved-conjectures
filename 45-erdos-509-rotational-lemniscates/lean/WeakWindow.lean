import WeakAdjoint
import HLip

open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

variable {k f : Test} {C δ d : ℝ} {w : Pt} {q : ℂ[X]} {r p : ℝ}

/-- Convolution preserves local Lipschitz bounds, independently of the size
of the derivatives of the kernel. -/
lemma Kernel.window (hk : Kernel k δ) (hf : LocallyIntegrable f) (hd : δ < d)
    (hl : ∀u ∈ closedBall w d, ∀v ∈ closedBall w d, |f u - f v| ≤ C * dist u v)
    {u : Pt} (hu : dist u w < d - δ) : ‖smear k f u - smear k f w‖ ≤ C * dist u w := by
  rw [smear_shift,smear_shift,←integral_sub (hk.int_shift hf u) (hk.int_shift hf w)]
  simp only [←sub_mul]
  refine hk.avg (f := fun t => f (u-t)-f (w-t)) ?_
  intro t ht
  have ht' : dist (w-t) w ≤ d := by simpa [dist_eq_norm] using ht.le.trans hd.le
  have hu' : dist (u-t) w ≤ d :=
    (dist_triangle (u-t) (w-t) w).trans (by
      rw [dist_sub_right]
      have h : dist (w-t) w = ‖t‖ := by simp
      linarith)
  rw [←dist_sub_right u w t]
  exact hl _ hu' _ ht'

lemma Kernel.ders (hk : Kernel k δ) (hf : LocallyIntegrable f) (hd : δ < d)
    (hc : 0 ≤ C) (hl : ∀u ∈ closedBall w d, ∀v ∈ closedBall w d, |f u - f v| ≤ C * dist u v) :
    |dx (smear k f) w| ≤ C ∧ |ds (smear k f) w| ≤ C := by
  have h := (smear_smooth hk.smooth hk.compact hf).differentiable (by simp)
  have he := sub_pos.mpr hd
  constructor
  · rw [← Real.norm_eq_abs]
    apply (dx_eq h w.1 w.2).le_of_lip' hc
    filter_upwards [Metric.ball_mem_nhds w.1 he] with t ht
    have hu : dist (t,w.2) w = ‖t-w.1‖ := by rw [Prod.dist_eq];simp [dist_eq_norm]
    rw [←hu]
    exact hk.window hf hd hl (by rw [hu,←dist_eq_norm];exact ht)
  · rw [← Real.norm_eq_abs]
    apply (ds_eq h w.1 w.2).le_of_lip' hc
    filter_upwards [Metric.ball_mem_nhds w.2 he] with t ht
    have hu : dist (w.1,t) w = ‖t-w.2‖ := by rw [Prod.dist_eq];simp [dist_eq_norm]
    rw [←hu]
    exact hk.window hf hd hl (by rw [hu,←dist_eq_norm];exact ht)

def foldPt (w : Pt) : Pt := (w.1,|w.2|)

lemma fold_nonexp (u v : Pt) : dist (foldPt u) (foldPt v) ≤ dist u v := by
  simp only [foldPt,Prod.dist_eq,Real.dist_eq]
  exact max_le_max le_rfl (abs_abs_sub_abs_le_abs_sub _ _)

lemma fold_fix (w : Pt) (hw : 0 ≤ w.2) : foldPt w = w := by
  simp [foldPt,abs_of_nonneg hw]

lemma Kernel.weight_ders (hk : Kernel k δ) (hb : Balanced q r) (hw : 0 ≤ w.2) (hd : δ < d)
    (hc : 0 ≤ C) (hl : ∀u ∈ closedBall w d, ∀v ∈ closedBall w d,
      |weight q r p u - weight q r p v| ≤ C * dist u v) :
    |dx (Phi q r p k) w| ≤ C ∧ |ds (Phi q r p k) w| ≤ C := by
  apply hk.ders (weight_even hb p).locallyIntegrable hd hc
  intro u hu v hv
  have hm (t : Pt) (ht : t ∈ closedBall w d) : foldPt t ∈ closedBall w d := by
    exact mem_closedBall.mpr ((show dist (foldPt t) w ≤ dist t w from
      by simpa only [fold_fix w hw] using fold_nonexp t w).trans (mem_closedBall.mp ht))
  exact (hl _ (hm u hu) _ (hm v hv)).trans (mul_le_mul_of_nonneg_left (fold_nonexp u v) hc)

lemma Kernel.weight_val (hk : Kernel k δ) (hw : 0 ≤ w.2) (hd : δ < d)
    (hl : ∀u ∈ closedBall w d, 0 ≤ u.2 → |weight q r p u| ≤ C) :
    |Phi q r p k w| ≤ C := by
  rw [←Real.norm_eq_abs,Phi,smear_shift]
  apply hk.avg
  intro t ht
  have hh : dist (w-t) w ≤ d := by simpa [dist_eq_norm] using ht.le.trans hd.le
  have hm : dist (foldPt (w-t)) w ≤ d :=
    (show dist (foldPt (w-t)) w ≤ dist (w-t) w by
      simpa only [fold_fix w hw] using fold_nonexp (w-t) w).trans hh
  exact hl _ (mem_closedBall.mpr hm) (abs_nonneg _)

end Weak
#print axioms Weak.Kernel.weight_ders
end Split509
