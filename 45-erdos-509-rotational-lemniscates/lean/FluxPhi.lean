import WeakWindow
import HTail
import FluxRadius

open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509.Weak

variable {q : ℂ[X]} {r : ℝ}

/-- The two side strips are beyond the horizontal support of the *derivative*
even after reflecting and smoothing at any radius less than one. -/
theorem side_Phi (hb : Balanced q r) (p : ℝ) :
    ∃ K : ℝ, 10 ≤ K ∧ ∀ᶠ S : ℝ in atTop, ∀ {k : Test} {δ : ℝ},
      Kernel k δ → δ < 1 → ∀ u : Pt, K * exp S ≤ |u.1| → 0 ≤ u.2 → u.2 ≤ S+1 →
      dx (Phi q r p k) u = 0 ∧ ds (Phi q r p k) u = 0 := by
  obtain ⟨B,hB,h⟩ := hb.H_tail p
  refine ⟨B + exp 3 + 10, by linarith [exp_pos 3],?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with S hS
  intro k δ hk hd u hx h0 hs
  have he (w : Pt) (hw : w ∈ closedBall u 1) :
      weight q r p w = - W (profile q r) p := by
    simp only [mem_closedBall,Prod.dist_eq,Real.dist_eq,max_le_iff] at hw
    have hu : |u.1| ≤ |w.1|+1 := by
      have hh := abs_sub_abs_le_abs_sub u.1 w.1
      rw [abs_sub_comm u.1] at hh
      linarith [hw.1]
    have hz : exp (w.2+1) ≤ exp S * exp 3 := by
      rw [← exp_add, exp_le_exp]
      linarith [(abs_le.mp hw.2).2]
    have ht := le_mul_of_one_le_right (show 0 ≤ B+10 by positivity) (one_le_exp_iff.mpr hS)
    exact h _ _ (by linarith)
  have hl : ∀ a ∈ closedBall u 1, ∀ b ∈ closedBall u 1,
      |weight q r p a - weight q r p b| ≤ 0 * dist a b := by
    intro a ha b hb'
    simp [he a ha, he b hb']
  simpa only [abs_nonpos_iff] using hk.weight_ders hb h0 hd (le_refl 0) hl

/-- Uniform derivative control along the upper edge, independent of the mollifier. -/
theorem top_Phi (hb : Balanced q r) (p : ℝ) :
    ∃ C>0, ∀ᶠ S : ℝ in atTop, ∀ {k : Test} {δ : ℝ}, Kernel k δ → δ < 1 →
      ∀ u : Pt, S ≤ u.2 → |dx (Phi q r p k) u| ≤ C ∧ |ds (Phi q r p k) u| ≤ C := by
  obtain ⟨C,hC,T,hT,hl⟩ := hb.H_tail_lip2 p
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T] with S hS
  intro k δ hk hd u hu
  apply hk.weight_ders hb (by linarith) hd (by positivity)
  intro a ha b hb'
  refine (hl u.1 u.2 (hS.trans hu) a ha b hb').trans ?_
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  linarith [mul_le_mul_of_nonneg_left (le_max_left |a.1-b.1| |a.2-b.2|) hC.le,
    mul_le_mul_of_nonneg_left (le_max_right |a.1-b.1| |a.2-b.2|) hC.le]

#print axioms side_Phi
#print axioms top_Phi
end Split509.Weak
