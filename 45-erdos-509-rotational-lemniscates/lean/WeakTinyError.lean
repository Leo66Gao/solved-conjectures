import WeakError
import WeakTiny

open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

variable {p B C D S : ℝ} {χ f : Test} {u : Pt}

lemma tiny_err (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hS : 0 < S)
    (h₁ : |Chart.A p u| ≤ B*S ∧ |Chart.L p u| ≤ B*S ∧ |Chart.M p u| ≤ B*S)
    (h₂ : |dx χ u| ≤ C*S ∧ |ds χ u| ≤ C*S ∧ |dx (dx χ) u| ≤ C*S^2 ∧
      |dx (ds χ) u| ≤ C*S^2 ∧ |ds (ds χ) u| ≤ C*S^2)
    (h₃ : |f u| ≤ D/S^2 ∧ |dx f u| ≤ D/S ∧ |ds f u| ≤ D/S) :
    |err p χ f u| ≤ 9*B*C*D*S := by
  obtain ⟨ha,hl,hm⟩ := h₁
  obtain ⟨hx,hs,hxx,hxs,hss⟩ := h₂
  obtain ⟨hv,hr,ht⟩ := h₃
  have one {a : ℝ} (h : |a| ≤ C*S^2) : |a*f u| ≤ C*D := by
    rw [abs_mul]
    exact (mul_le_mul h hv (abs_nonneg _) (by positivity)).trans (le_of_eq (by field_simp))
  have two {a b : ℝ} (h : |a| ≤ C*S) (h' : |b| ≤ D/S) : |a*b| ≤ C*D := by
    rw [abs_mul]
    exact (mul_le_mul h h' (abs_nonneg _) (by positivity)).trans (le_of_eq (by field_simp))
  have cross {a b c : ℝ} (h : |a| ≤ C*S^2)
      (h' : |b| ≤ C*S) (h'' : |c| ≤ D/S) : |a*f u + 2*b*c| ≤ 3*C*D := by
    rw [mul_assoc (2:ℝ)]
    apply (abs_add_le _ _).trans
    rw [abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [one h,two h' h'']
  have mix : |dx (ds χ) u * f u + dx χ u * ds f u + ds χ u * dx f u| ≤ 3*C*D :=
    (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (one hxs) (two hx ht))) (two hs hr)).trans (le_of_eq (by ring)))
  unfold err
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  rw [abs_mul,abs_mul,abs_mul]
  refine (add_le_add (add_le_add
    (mul_le_mul ha (cross hss hs ht) (abs_nonneg _) (by positivity))
    (mul_le_mul hl mix (abs_nonneg _) (by positivity)))
    (mul_le_mul hm (cross hxx hx hr) (abs_nonneg _) (by positivity))).trans ?_
  exact le_of_eq (by ring)

end Weak
#print axioms Weak.tiny_err
end Split509
