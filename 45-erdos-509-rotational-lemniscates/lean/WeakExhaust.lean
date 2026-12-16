import WeakKernel

open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

/-- The two-dimensional cutoff is constant away from three transition layers.
The support of horizontal derivatives is placed in the range of constant H. -/
structure Exhaust (p K C S : ℝ) (χ : Test) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  pole : (p,0) ∉ tsupport χ
  nonneg : ∀u, 0 ≤ χ u
  le_one : ∀u, χ u ≤ 1
  edge : ∀x, ds χ (x,0) = 0
  core : ∀u, 2/S ≤ ‖u-(p,0)‖ → |u.1| ≤ K * exp S → |u.2| ≤ S → χ u = 1
  lip : ∀ x s t, 3 ≤ |x| ∨ 3 ≤ min s t → |χ (x,s)-χ (x,t)| ≤ C * |s-t|
  layers : ∀u : Pt, 0 ≤ u.2 →
    (dx χ u = 0 ∧ ds χ u = 0 ∧ dx (dx χ) u = 0 ∧ dx (ds χ) u = 0 ∧ ds (ds χ) u = 0) ∨
    (1/S ≤ ‖u-(p,0)‖ ∧ ‖u-(p,0)‖ ≤ 2/S ∧
      |dx χ u| ≤ C*S ∧ |ds χ u| ≤ C*S ∧ |dx (dx χ) u| ≤ C*S^2 ∧
      |dx (ds χ) u| ≤ C*S^2 ∧ |ds (ds χ) u| ≤ C*S^2) ∨
    (K * exp S ≤ |u.1| ∧ |u.1| ≤ 2*(K * exp S) ∧ u.2 ≤ S+1 ∧
      |dx χ u| ≤ C/(K * exp S) ∧ |ds χ u| ≤ C ∧ |dx (dx χ) u| ≤ C/(K * exp S)^2 ∧
      |dx (ds χ) u| ≤ C/(K * exp S) ∧ |ds (ds χ) u| ≤ C) ∨
    (|u.1| ≤ K * exp S ∧ S ≤ u.2 ∧ u.2 ≤ S+1 ∧
      dx χ u = 0 ∧ |ds χ u| ≤ C ∧ dx (dx χ) u = 0 ∧ dx (ds χ) u = 0 ∧ |ds (ds χ) u| ≤ C)

end Weak
end Split509
