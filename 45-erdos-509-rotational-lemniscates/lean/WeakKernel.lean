import WeakConvolution


open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

/-- Signed reflection for the mixed coefficient. -/
def oddExt (B : Test) (u : Pt) : ℝ := (if u.2 = 0 then 0 else if u.2 < 0 then -1 else 1) * B (u.1,|u.2|)

lemma parity_oddExt (B : Test) : Parity (oddExt B) (-1) := by
  intro u
  simp only [oddExt,reflect,neg_eq_zero,neg_lt_zero,abs_neg]
  rcases lt_trichotomy u.2 0 with h|h|h
  · simp [h,h.ne,h.not_gt]
  · simp [h]
  · simp [h,h.ne',h.not_gt]

structure Kernel (k : Test) (δ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ k
  compact : HasCompactSupport k
  refl : Parity k 1
  inv : ∀u, k (-u) = k u
  nonneg : ∀u, 0 ≤ k u
  mass : (∫u,k u) = 1
  support : ∀u, δ ≤ ‖u‖ → k u=0

variable {k f : Test} {δ : ℝ}

lemma smear_shift (k f : Test) (u : Pt) : smear k f u = ∫v,f (u-v) * k v := by
  rw [smear_eq,←integral_sub_left_eq_self (fun v => f (u-v) * k v) volume u]
  simp

lemma Kernel.int (hk : Kernel k δ) : Integrable k :=
  hk.smooth.continuous.integrable_of_hasCompactSupport hk.compact

lemma Kernel.avg (hk : Kernel k δ) {C : ℝ} (hb : ∀v, ‖v‖ < δ → ‖f v‖ ≤ C) :
    ‖∫v, f v * k v‖ ≤ C := by
  calc
    _ ≤ ∫v, C * k v := by
      refine norm_integral_le_of_norm_le (hk.int.const_mul C) ?_
      filter_upwards with v
      rcases lt_or_ge ‖v‖ δ with hv|hv
      · rw [norm_mul,Real.norm_eq_abs (k v),abs_of_nonneg (hk.nonneg _)]
        exact mul_le_mul_of_nonneg_right (hb v hv) (hk.nonneg _)
      simp [hk.support _ hv]
    _ = _ := by rw [integral_const_mul,hk.mass,mul_one]

lemma Kernel.bound (hk : Kernel k δ) (_hf : Integrable f) (C : ℝ)
    (hb : ∀u, ‖f u‖ ≤ C) (u : Pt) : ‖smear k f u‖ ≤ C := by
  rw [smear_shift]
  exact hk.avg fun _ _ => hb _

lemma Kernel.int_shift (hk : Kernel k δ) (hf : LocallyIntegrable f) (u : Pt) :
    Integrable (fun v => f (u-v) * k v) := by
  have hh : Integrable (fun v => f v * k (u-v)) := hk.compact.convolutionExists_right
    (ContinuousLinearMap.mul ℝ ℝ) hf hk.smooth.continuous u
  simpa using hh.comp_sub_left u

lemma Kernel.approx (hk : Kernel k δ) (hf : LocallyIntegrable f) (u : Pt)
    {C : ℝ} (hb : ∀v, ‖v‖ < δ → ‖f (u-v) - f u‖ ≤ C) : ‖smear k f u - f u‖ ≤ C := by
  have hh := hk.avg (f := fun v => f (u-v)-f u) hb
  simp only [sub_mul] at hh
  rw [integral_sub (hk.int_shift hf u) (hk.int.const_mul _),integral_const_mul,hk.mass,mul_one,
    ←smear_shift] at hh
  exact hh

lemma smear_lim {k : ℕ → Test} {δ : ℕ → ℝ} (hf : Integrable f) (hK : ∀n, Kernel (k n) (δ n))
    (hd : Tendsto δ atTop (𝓝 0)) {u : Pt} (hc : ContinuousAt f u) :
    Tendsto (fun n => smear (k n) f u) atTop (𝓝 (f u)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,hpos,h⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hε)
  filter_upwards [hd.eventually (gt_mem_nhds hpos)] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((hK n).approx hf.locallyIntegrable u ?_) (half_lt_self hε)
  intro v hv
  rw [← dist_eq_norm]
  apply le_of_lt (h _)
  simpa [dist_eq_norm] using hv.trans hn

end Weak
#print axioms Weak.smear_lim
end Split509
