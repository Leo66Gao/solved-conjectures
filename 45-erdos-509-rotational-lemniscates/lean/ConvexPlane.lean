import ConvexLine
import WeakGraph
import Mathlib.Analysis.Convex.Deriv
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}

variable {R : ℝ → ℝ} {δ : ℝ}

lemma convex_mono (hc : ConvexOn ℝ (Ici 0) R) (h0 : HasDerivWithinAt R 0 (Ici 0) 0) :
    MonotoneOn R (Ici 0) := by
  intro s hs t ht he
  rcases he.eq_or_lt with he|he
  · rw [he]
  have hl : 0 ≤ slope R s t := by
    rcases (show 0 ≤ s from hs).eq_or_lt with h|h
    · subst s; exact hc.le_slope_of_hasDerivWithinAt (mem_Ici.mpr le_rfl) ht he h0
    rw [slope_def_field]
    apply (hc.slope_mono_adjacent (mem_Ici.mpr le_rfl) ht h he).trans'
    rw [←slope_def_field]
    exact hc.le_slope_of_hasDerivWithinAt (mem_Ici.mpr le_rfl) hs h h0
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr he),zero_mul,sub_nonneg] at hl
  exact hl

lemma convex_top (hc : ConvexOn ℝ (Ici 0) R) (htail : ∀ᶠ z in atTop, R z = z*a + d) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → R t - R s ≤ a*(t-s) := by
  intro s t hs ht
  rcases ht.eq_or_lt with he|he
  · simp [he]
  obtain ⟨u,hu,hu'⟩ := (htail.and (eventually_gt_atTop t)).exists
  obtain ⟨v,hv,hv'⟩ := (htail.and (eventually_gt_atTop u)).exists
  have hh := (hc.slope_mono_adjacent hs (hs.trans (he.trans hu').le) he hu').trans
    (hc.slope_mono_adjacent (hs.trans ht) (hs.trans ((he.trans hu').trans hv').le) hu' hv')
  rw [hu,hv,show v*a+d - (u*a+d) = a*(v-u) by ring,mul_div_cancel_right₀ _ (sub_pos.mpr hv').ne',
    div_le_iff₀ (sub_pos.mpr he)] at hh
  exact hh

theorem Balanced.convex_comp (h : Balanced q r) (hs : StarInput (profile q r) p) {R : Weak.Test}
    {a : ℝ → ℝ} (hc : ∀ x, ConvexOn ℝ (Ici 0) (fun s => R (x,s)))
    (hm : ∀ x, MonotoneOn (fun s => R (x,s)) (Ici 0))
    (hl : ∀ (x s t : ℝ), 0 ≤ s → s ≤ t → R (x,t) - R (x,s) ≤ a x*(t-s))
    (hi : Integrable a) (hI : Integrable (Weak.atGraph (green q r) R - Weak.atGraph slitGreen R)) :
    (∫ z, (Weak.atGraph (green q r) R - Weak.atGraph slitGreen R) z) ≤
      W (profile q r) p * ∫ x, a x := by
  let e := Complex.measurableEquivRealProd.symm
  have he : MeasurePreserving e volume volume := Complex.volume_preserving_equiv_real_prod.symm
  have hint := (he.integrable_comp_emb e.measurableEmbedding).mpr hI
  rw [← he.integral_comp e.measurableEmbedding]
  erw [integral_prod _ hint, ← integral_const_mul]
  apply integral_mono hint.integral_prod_left (hi.const_mul _)
  intro x
  have hx : ∀ y, e (x,y) = xy x y := by
    intro y
    apply Complex.ext <;> simp [e,xy]
  simp only [Function.comp_apply,hx,Pi.sub_apply,Weak.atGraph,xy_re]
  exact h.convex_line hs x (hc x) (hm x) (hl x)

theorem Balanced.convex_comp_tail (h : Balanced q r) (hs : StarInput (profile q r) p) {R : Weak.Test}
    {a d : ℝ → ℝ} (hc : ∀ x, ConvexOn ℝ (Ici 0) (fun s => R (x,s)))
    (h0 : ∀ x, HasDerivWithinAt (fun s => R (x,s)) 0 (Ici 0) 0)
    (htail : ∀ x, ∀ᶠ s in atTop, R (x,s) = s * a x + d x)
    (hi : Integrable a) (hI : Integrable (Weak.atGraph (green q r) R - Weak.atGraph slitGreen R)) :
    (∫ z, (Weak.atGraph (green q r) R - Weak.atGraph slitGreen R) z) ≤
      W (profile q r) p * ∫ x, a x :=
  h.convex_comp hs hc (fun x => convex_mono (hc x) (h0 x))
    (fun x => convex_top (hc x) (htail x)) hi hI
#print axioms Balanced.convex_comp_tail
end Split509
