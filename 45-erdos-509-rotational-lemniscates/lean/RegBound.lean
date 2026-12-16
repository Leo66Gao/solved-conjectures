import RegCoeff
open Set Real Filter Topology MeasureTheory Metric
open scoped ContDiff
noncomputable section
namespace Split509.Chart
open Weak
variable {p x s : ℝ} {f φ : Test} {z : ℝ × ℝ}

lemma tensor_norm {D : ℝ} (hd : ‖fderiv ℝ (branch p z) z‖ ^ 2 ≤ D) :
    |A p z| ≤ 2*D ∧ |L p z| ≤ 2*D ∧ |M p z| ≤ 2*D := by
  let f := branch p z
  have he (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) : |fderiv ℝ f z v| ≤ ‖fderiv ℝ f z‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f z).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have hx : |dx f z| ≤ ‖fderiv ℝ f z‖ := he (1,0) (by simp [Prod.norm_def])
  have hs : |ds f z| ≤ ‖fderiv ℝ f z‖ := he (0,1) (by simp [Prod.norm_def])
  have hd' : ‖fderiv ℝ f z‖ ^ 2 ≤ D := hd
  change |dx f z ^ 2| ≤ _ ∧ |2 * dx f z * ds f z| ≤ _ ∧ |ds f z ^ 2| ≤ _
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_pow, abs_pow]
  exact ⟨by nlinarith [abs_nonneg (dx f z)], by nlinarith [abs_nonneg (ds f z)],
    by nlinarith [abs_nonneg (ds f z)]⟩

theorem coeff_bound (hp : -2 < p) (hp' : p < 2) {K : Set (ℝ × ℝ)} (hk : IsCompact K)
    (hp0 : (p,0) ∉ K) :
    ∃ C > (0:ℝ), ∀ z ∈ K, 0 ≤ z.2 → |A p z| ≤ C ∧ |L p z| ≤ C ∧ |M p z| ≤ C := by
  have hc : IsClosed {z : ℝ × ℝ | b z.1 ≤ z.2} :=
    isClosed_le (b_continuous.comp continuous_fst) continuous_snd
  have hd : IsClosed {z : ℝ × ℝ | 2 ≤ |z.1|} := isClosed_le continuous_const continuous_fst.abs
  obtain ⟨C,hC⟩ := (hk.inter_right hc).exists_bound_of_continuousOn
    (f := fderiv ℝ (high p)) (by
      rintro ⟨x,s⟩ ⟨hx,hs⟩
      have hn : x ≠ p ∨ s ≠ 0 := by
        by_contra! h
        obtain ⟨rfl,rfl⟩ := h
        exact hp0 hx
      exact ((high_smooth hp hp' hs hn).continuousAt_fderiv (by simp)).continuousWithinAt)
  obtain ⟨D,hD⟩ := (hk.inter_right hd).exists_bound_of_continuousOn
    (f := fderiv ℝ (low p)) (by
      rintro ⟨x,s⟩ ⟨_,hs⟩
      exact ((low_smooth hp hp' hs s).continuousAt_fderiv (by simp)).continuousWithinAt)
  refine ⟨2*(C^2+D^2+1),by positivity,?_⟩
  rintro ⟨x,s⟩ hz hs
  apply tensor_norm
  dsimp only [branch]
  split_ifs with h
  · have hh := hC (x,s) ⟨hz,h⟩
    nlinarith [norm_nonneg (fderiv ℝ (high p) (x,s)),sq_nonneg D]
  · have hx : 2 ≤ |x| := by
      by_contra! h'
      have hz : b x = 0 := (slit_zero _).mpr (by simp [slit,h'.le])
      exact h (hz ▸ hs)
    have hh := hD (x,s) ⟨hz,hx⟩
    nlinarith [norm_nonneg (fderiv ℝ (low p) (x,s)),sq_nonneg C]

#print axioms coeff_bound
end Split509.Chart
