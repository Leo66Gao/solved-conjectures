import WeakError
import RegLayers
/-!
Sharp pointwise estimates of the product-rule errors in the two far layers.
-/
open Set Real Filter Topology MeasureTheory Metric
open scoped ContDiff
noncomputable section
namespace Split509.Weak

lemma side_err {p B C D R : ℝ} {χ f : Test} {u : Pt}
    (hB:0<B) (hC:0<C) (_hD:0<D) (hR:0<R)
    (h₁ : |Chart.A p u| ≤ B/R^2 ∧ |Chart.L p u| ≤ B/R ∧ |Chart.M p u| ≤ B)
    (h₂ : |dx χ u| ≤ C/R ∧ |ds χ u| ≤ C ∧ |dx (dx χ) u| ≤ C/R^2 ∧
      |dx (ds χ) u| ≤ C/R ∧ |ds (ds χ) u| ≤ C)
    (h₃ : |f u| ≤ D) (h₄ : dx f u = 0 ∧ ds f u = 0) : |err p χ f u| ≤ (3*B*C*D)/R^2 := by
  obtain ⟨ha,hl,hm⟩ := h₁
  obtain ⟨_,_,hxx,hxs,hss⟩ := h₂
  simp only [err,h₄.1,h₄.2,mul_zero,add_zero]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  simp only [abs_mul]
  calc
    _ ≤ B/R^2 * (C * D) + B/R * (C/R * D) + B * (C/R^2 * D) := by gcongr
    _ = _ := by ring

lemma top_err {p B C D E R : ℝ} {χ f : Test} {u : Pt}
    (hB:0<B) (hC:0<C) (_hD:0<D) (_hE:0<E) (hR:0<R)
    (h₁ : |Chart.A p u| ≤ B/R ∧ |Chart.L p u| ≤ B/R)
    (h₂ : dx χ u = 0 ∧ |ds χ u| ≤ C ∧ dx (dx χ) u = 0 ∧
      dx (ds χ) u = 0 ∧ |ds (ds χ) u| ≤ C)
    (h₃ : |f u| ≤ D) (h₄ : |dx f u| ≤ E ∧ |ds f u| ≤ E) :
    |err p χ f u| ≤ (B*C*(D+3*E))/R := by
  obtain ⟨ha,hl⟩ := h₁
  obtain ⟨hx,hs,hxx,hxs,hss⟩ := h₂
  obtain ⟨hfx,hfs⟩ := h₄
  simp only [err,hx,hxx,hxs,mul_zero,zero_mul,add_zero,zero_add]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul (Chart.L p u)]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)) _).trans ?_
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ B/R * (C * D + 2*C*E) + B/R * (C*E) := by gcongr
    _ = _ := by ring

#print axioms side_err
#print axioms top_err
end Split509.Weak
