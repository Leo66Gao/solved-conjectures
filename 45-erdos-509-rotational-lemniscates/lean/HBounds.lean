import Quadratic
import HTail
import HDuality
import Mathlib.Analysis.Convex.Deriv
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}



lemma Balanced.H_eq_clip (hb : Balanced q r) (p x s : ℝ) :
    H (profile q r) p x s = (∫ y, clippedDiff (profile q r) x s y) - W (profile q r) p := by
  rw [hb.clipped_exact p x s,add_sub_cancel_right]

theorem Balanced.H_cont (hb : Balanced q r) (p : ℝ) :
    Continuous (Function.uncurry (H (profile q r) p)) := by
  obtain ⟨B,hB,hh⟩ := hb.base
  rw [show Function.uncurry (H (profile q r) p) = (fun u : ℝ × ℝ =>
    (∫ y, clippedDiff (profile q r) u.1 u.2 y) - W (profile q r) p) from funext (fun u => hb.H_eq_clip _ _ _)]
  apply Continuous.sub _ continuous_const
  apply continuous_of_dominated
    (F:=fun u : ℝ × ℝ => clippedDiff (profile q r) u.1 u.2)
    (fun u => (hb.clipped_int u.1 u.2).aestronglyMeasurable)
    (fun u => Eventually.of_forall fun y => (abs_max_sub_max_le_abs _ _ _).trans (hh u.1 y))
    (integrable_inv_one_add_sq.const_mul B)
  filter_upwards with t
  exact (((profile_growth hb.degree hb.radius).cont.comp
    (continuous_fst.prodMk continuous_const)).max continuous_snd).sub
      ((G_growth.cont.comp (continuous_fst.prodMk continuous_const)).max continuous_snd)

theorem Balanced.H_bound (hb : Balanced q r) (p : ℝ) :
    ∃ C>0, ∀ x s, |H (profile q r) p x s| ≤ C := by
  obtain ⟨B,hB,hh⟩ := hb.base
  let C := ∫ y : ℝ, B * (1+y^2)⁻¹
  have hc : 0 ≤ C := integral_nonneg (fun _ => by positivity)
  refine ⟨C + |W (profile q r) p| + 1,by positivity,?_⟩
  intro x s
  have hh' : |∫ y, clippedDiff (profile q r) x s y| ≤ C := by
    rw [←Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul B) ?_
    exact Eventually.of_forall fun y => (abs_max_sub_max_le_abs _ _ _).trans (hh x y)
  rw [hb.H_eq_clip]
  exact (abs_sub _ _).trans (by linarith)

lemma Balanced.H_neg (hb : Balanced q r) (p x s : ℝ) (hs : s ≤ 0) :
    H (profile q r) p x s = -deficit (profile q r) p x := by
  have he : (fun y => hinge (profile q r) G x y s) = fun _ => 0 := by
    funext y
    rw [hinge, max_eq_right (sub_nonpos.mpr (hs.trans (prof_nn hb.degree hb.radius x y))),
      max_eq_right (sub_nonpos.mpr (hs.trans (G_nonneg x y))),sub_self]
  rw [H,he,integral_zero,zero_sub]
#print axioms Balanced.H_cont
#print axioms Balanced.H_bound
end Split509
