import FluxKernel
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}


lemma vertical_H (hb : Balanced q r) (p : ℝ) :
    ∃ C > (0:ℝ), ∀ (x s s₁ s₂ : ℝ), s₁ ≤ s+1 → s₂ ≤ s+1 →
    |H (profile q r) p x s₁ - H (profile q r) p x s₂| ≤ C * exp s * |s₁-s₂| := by
  obtain ⟨B,hB,he⟩ := hb.base
  refine ⟨4*exp (1+B),by positivity,?_⟩
  intro x s s₁ s₂ hs₁ hs₂
  let R := exp (s+(1+B))
  have hr : 0 < R := exp_pos _
  let f := fun t => clippedDiff (profile q r) x s₁ t - clippedDiff (profile q r) x s₂ t
  have hoff (t : ℝ) (ht : t ∉ Icc (-R) R) : f t = 0 := by
    have hg : s+(1+B) < G x t := by
      by_contra! h
      refine ht (abs_le.mp ((G_vertical x t).trans ?_))
      rw [sinh_eq]
      have h' : exp (G x t) ≤ R := exp_le_exp.mpr h
      linarith [exp_pos (-G x t)]
    have hh := he x t
    rw [Real.norm_eq_abs,←div_eq_mul_inv] at hh
    have h' := (abs_le.mp hh).1
    have hk : s+1 < profile q r x t := by
      linarith [div_le_self hB.le (by nlinarith [sq_nonneg t] : 1 ≤ 1+t^2)]
    unfold f clippedDiff
    rw [max_eq_left (hs₁.trans hk.le),max_eq_left (by linarith : s₁ ≤ G x t),
      max_eq_left (hs₂.trans hk.le),max_eq_left (by linarith : s₂ ≤ G x t),sub_self]
  rw [←add_sub_add_right_eq_sub _ _ (W (profile q r) p),←hb.clipped_exact,←hb.clipped_exact,
    ←integral_sub (hb.clipped_int x s₁) (hb.clipped_int x s₂), ← Real.norm_eq_abs,
    ←setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
  refine (norm_setIntegral_le_of_norm_le_const (C:=2*|s₁-s₂|) isCompact_Icc.measure_lt_top ?_).trans ?_
  · intro t _
    dsimp only [f,clippedDiff]
    rw [Real.norm_eq_abs,sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    rw [two_mul,max_comm _ s₁,max_comm _ s₂,max_comm (G x t) s₁,max_comm (G x t) s₂]
    exact add_le_add (abs_max_sub_max_le_abs _ _ _) (abs_max_sub_max_le_abs _ _ _)
  · rw [Real.volume_real_Icc_of_le (by linarith)]
    unfold R
    rw [exp_add]
    exact le_of_eq (by ring)
end Flux

open Flux
variable {q : ℂ[X]} {r : ℝ}

/-- Uniform, anisotropic Lipschitz bound in unit boxes far above the axis. -/
theorem Balanced.H_tail_lip (hb : Balanced q r) (p : ℝ) :
    ∃ C > (0:ℝ), ∃ S > (0:ℝ), ∀ (x s : ℝ), S ≤ s →
    ∀ u ∈ closedBall (x,s) 1, ∀ v ∈ closedBall (x,s) 1,
      |H (profile q r) p u.1 u.2 - H (profile q r) p v.1 v.2| ≤
        C * |u.1-v.1| + C * exp s * |u.2-v.2| := by
  obtain ⟨A,hA,T,h₁⟩ := horizontal_H hb p
  obtain ⟨B,hB,h₂⟩ := vertical_H hb p
  refine ⟨max A B, hA.trans_le (le_max_left _ _), max 1 (T+1),
    zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x s hs u hu v hv
  have hk (w : ℝ × ℝ) (h : w ∈ closedBall (x,s) 1) :
      |w.1-x| ≤ 1 ∧ |w.2-s| ≤ 1 := by
    simpa [mem_closedBall,Prod.dist_eq,Real.dist_eq,max_le_iff] using h
  obtain ⟨hu₁,hu₂⟩ := hk u hu
  obtain ⟨hv₁,hv₂⟩ := hk v hv
  have htu : T ≤ u.2 := by linarith [(abs_le.mp hu₂).1,(le_max_right 1 (T+1)).trans hs]
  apply (abs_sub_le _ (H (profile q r) p v.1 u.2) _).trans
  refine add_le_add ((h₁ htu hu₁ hv₁).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (abs_nonneg _))) ?_
  have h := h₂ v.1 s u.2 v.2 (by linarith [(abs_le.mp hu₂).2]) (by linarith [(abs_le.mp hv₂).2])
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (exp_pos s).le) (abs_nonneg _))

#print axioms Balanced.H_tail_lip
end Split509
