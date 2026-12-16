import HQuad
import ConvexLine
import WeakMask
import FluxPrimitive
import Mathlib.Analysis.Convex.Deriv
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped ContDiff NNReal ENNReal
noncomputable section
namespace Split509
open Weak
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}


variable {R : Weak.Test}

lemma vert_recover (hR : ContDiff ℝ ∞ R) (x s : ℝ) :
    prim (ds R) (x,s) = R (x,s) - R (x,0) := by
  have hc : Continuous (fun t => ds R (x,t)) := (ds_inf hR).continuous.comp (by fun_prop)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => R (x,t)) (fun t _ => ds_eq (hR.differentiable (by simp)) x t)
    (hc.intervalIntegrable _ _)

lemma twice_recover (hR : ContDiff ℝ ∞ R) (h0 : ∀ x, ds R (x,0)=0) (x s : ℝ) :
    prim (prim (ds (ds R))) (x,s) = R (x,s) - R (x,0) := by
  have he : prim (ds (ds R)) = ds R := by
    funext u
    rw [vert_recover (ds_inf hR) u.1 u.2,h0,sub_zero]
  rw [he,vert_recover hR]

lemma twice_hinge (hR : ContDiff ℝ ∞ R) (h0 : ∀ x, ds R (x,0)=0) (x s : ℝ) (hs : 0 ≤ s) :
    R (x,s) - R (x,0) = ∫ t in Ici 0, (max s t - t) * ds (ds R) (x,t) := by
  rw [← twice_recover hR h0,twice_eq (ds_inf (ds_inf hR)),intervalIntegral.integral_of_le hs,
    setIntegral_congr_set Ioc_ae_eq_Icc,← integral_indicator measurableSet_Icc,
    ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro t
  simp only [indicator,mem_Icc,mem_Ici]
  split_ifs <;> grind

lemma vert_compact {B : Weak.Test} (hk : HasCompactSupport B) (x : ℝ) :
    HasCompactSupport (fun s => B (x,s)) := by
  have he : Isometry (fun s : ℝ => (x,s)) :=
    Isometry.of_dist_eq (fun s t => by simp [Prod.dist_eq])
  exact hk.comp_isClosedEmbedding he.isClosedEmbedding

lemma twice_section_int {B : Weak.Test} (hc : Continuous B) (hk : HasCompactSupport B)
    (x s : ℝ) : IntegrableOn (fun t => (max s t - t) * B (x,t)) (Ici 0) := by
  have hh : Continuous (fun t => (max s t - t) * B (x,t)) :=
    Continuous.mul (by fun_prop) (hc.comp (by fun_prop))
  exact (hh.integrable_of_hasCompactSupport ((vert_compact hk x).mul_left
    (f:=fun t => max s t - t))).integrableOn

lemma hinge_difference (hR : ContDiff ℝ ∞ R) (hk : HasCompactSupport (ds (ds R)))
    (h0 : ∀ x, ds R (x,0)=0) (x s v : ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v) :
    R (x,s) - R (x,v) = ∫ t in Ici 0, (max s t - max v t) * ds (ds R) (x,t) := by
  have hc := (ds_inf (ds_inf hR)).continuous
  rw [←sub_sub_sub_cancel_right _ _ (R (x,0)),twice_hinge hR h0 x s hs,twice_hinge hR h0 x v hv,
    ← integral_sub (twice_section_int hc hk x s) (twice_section_int hc hk x v)]
  apply setIntegral_congr_fun measurableSet_Ici
  intro t _
  dsimp only
  ring

lemma Balanced.clipped_exact (hb : Balanced q r) (p x s : ℝ) :
    (∫ y, clippedDiff (profile q r) x s y) = H (profile q r) p x s + W (profile q r) p := by
  have he : clippedDiff (profile q r) x s = fun t =>
      profile q r x t - G x t + hinge (profile q r) G x t s := by
    funext t
    unfold clippedDiff hinge
    grind
  have hi : Integrable (fun t => hinge (profile q r) G x t s) := by
    refine (hb.integrable x).norm.mono' ?_ (Eventually.of_forall fun _ => hinge_abs _ _ _ _)
    have h1 := prof_cont hb.radius q x
    have h2 := G_cont x
    have hc' : Continuous (fun t => hinge (profile q r) G x t s) := by unfold hinge; fun_prop
    exact hc'.aestronglyMeasurable
  rw [he,integral_add (hb.integrable x) hi,H,deficit,W,W]
  ring

lemma Balanced.clipped_fubini (hb : Balanced q r) (x : ℝ) {B : Weak.Test}
    (hc : Continuous B) (hk : HasCompactSupport B) :
    Integrable (Function.uncurry (fun y s => clippedDiff (profile q r) x s y * B (x,s)))
      (volume.prod (volume.restrict (Ici 0))) := by
  have hc' : Continuous (fun t => B (x,t)) := hc.comp (by fun_prop)
  have hi := hc'.integrable_of_hasCompactSupport (μ:=volume) (vert_compact hk x)
  refine ((hb.integrable x).norm.mul_prod hi.norm.integrableOn).mono' ?_ ?_
  · have h1 := prof_cont hb.radius q x
    have h2 := G_cont x
    have hh : Continuous (fun t : ℝ × ℝ => clippedDiff (profile q r) x t.2 t.1 * B (x,t.2)) :=
      (((h1.comp continuous_fst).max continuous_snd).sub
        ((h2.comp continuous_fst).max continuous_snd)).mul (hc'.comp continuous_snd)
    exact hh.aestronglyMeasurable
  filter_upwards with z
  simp only [Function.uncurry, norm_mul]
  exact mul_le_mul_of_nonneg_right (abs_max_sub_max_le_abs _ _ _) (norm_nonneg _)

lemma Balanced.H_line (hb : Balanced q r) (p x : ℝ)
    (hR : ContDiff ℝ ∞ R) (hk : HasCompactSupport (ds (ds R)))
    (h0 : ∀ x, ds R (x,0)=0) :
    (∫ y, R (x,profile q r x y) - R (x,G x y)) =
      ∫ s in Ici 0, (H (profile q r) p x s + W (profile q r) p) * ds (ds R) (x,s) := by
  calc
    _ = ∫ y, ∫ s in Ici 0, clippedDiff (profile q r) x s y * ds (ds R) (x,s) := by
      exact integral_congr_ae (Eventually.of_forall fun y =>
        hinge_difference hR hk h0 x _ _ (prof_nn hb.degree hb.radius x y) (G_nonneg x y))
    _ = _ := by
      rw [integral_integral_swap (hb.clipped_fubini x (ds_inf (ds_inf hR)).continuous hk)]
      apply setIntegral_congr_fun measurableSet_Ici
      intro s _
      dsimp only
      rw [integral_mul_const,hb.clipped_exact p x s]

theorem Balanced.H_duality (hb : Balanced q r) (p : ℝ)
    (hR : ContDiff ℝ ∞ R) (hX : Weak.Horiz R) (hk : HasCompactSupport (ds (ds R)))
    (h0 : ∀ x, ds R (x,0)=0) :
    (∫ z, (Weak.atGraph (green q r) R - Weak.atGraph slitGreen R) z) =
    ∫ x, ∫ s in Ici 0, (H (profile q r) p x s + W (profile q r) p) * ds (ds R) (x,s) := by
  have hc := (ds_inf (ds_inf hR)).continuous
  obtain ⟨L,hL⟩ := prim_prim_lip hc hk
  have hl (x : ℝ) : LipschitzWith L (fun s => R (x,s)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have hh := (hL _ hc (fun _ => le_rfl) x).dist_le_mul s t
    simp only [twice_recover hR h0,Real.dist_eq,sub_sub_sub_cancel_right] at hh
    simpa [Real.dist_eq] using hh
  rw [diff_fubini hb hR.continuous hX hl]
  exact integral_congr_ae (Eventually.of_forall fun x => hb.H_line p x hR hk h0)
#print axioms Balanced.H_duality
end Split509
