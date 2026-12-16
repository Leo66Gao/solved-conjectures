import WeakTinyError
import RegError
import FluxPhi
import FluxBoxes
import FluxExhaust
import CurtainExhaust

/-!
The planar energy comparison. The proof uses compact cutoffs in the (x,s)
half-plane, transferring the derivatives onto the smoothed clipped potential
before applying positivity of the actual graph tensor. The error constants
below are uniform in the mollification parameter. Thus we first remove the
mollifier and only afterwards remove the physical graph cutoffs.
-/
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

variable {q : ℂ[X]} {r p : ℝ}

/-- The apparent pole costs O(1/S), as does the top edge of the rectangle.
The vertical sides, placed where the clipped potential is constant, cost
only O(S exp(-S)). None of these estimates assumes a smooth level set. -/
theorem finite_comparison (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ C>0, ∃ D : ℝ, ∀ᶠ S : ℝ in atTop,
      ∃ χ : Test, Exhaust p K C S χ ∧
        (∫ z, atGraph (green q r) χ z * ‖∇ (trialC q r p) z‖ ^2) -
        (∫ z, atGraph slitGreen χ z * ‖∇ (refC p) z‖ ^2) ≤ D/S := by
  obtain ⟨K,hK,hsφ⟩ := side_Phi hb p
  have hk : 1 ≤ K := by linarith
  obtain ⟨C,hC,hex⟩ := exists_exhaust hp hp' hk
  obtain ⟨D,hD,hh⟩ := hb.H_bound p
  obtain ⟨E,hE,htφ⟩ := top_Phi hb p
  obtain ⟨F,hF,hpφ⟩ := tiny_Phi hb hp hp' hs
  obtain ⟨A,hA,hpA⟩ := tiny_coeff hp hp'
  obtain ⟨X,hX,hsA⟩ := Chart.side_tail hp hp' hK
  obtain ⟨T,hT,htA⟩ := Chart.top_tail hp hp'
  let B := max (9*A*C*F) (max (3*X*C*D) (T*C*(D+3*E)))
  have hb₁ : 9*A*C*F ≤ B := le_max_left _ _
  have hb₂ : 3*X*C*D ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hb₃ : T*C*(D+3*E) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hb₁
  refine ⟨K,hk,C,hC,100*B*(1+K),?_⟩
  filter_upwards [eventually_ge_atTop 1,hex,hsφ,htφ,hpφ,hpA,hsA,htA]
    with S hS hχ hside htop htiny htinyA hsideA htopA
  obtain ⟨χ,he⟩ := hχ
  have hS' := zero_lt_one.trans_le hS
  obtain ⟨J,hJ,hj,hbox⟩ := error_majorant (p:=p) hk hB hS
  refine ⟨χ,he,le_trans (he.graph_upper hb hp hp' hs (d := 1/S) (by positivity) hJ ?_) hj⟩
  intro k δ hkernel hδ u hu
  have hd : δ < 1 := hδ.trans_le (one_div_le_one_div_of_le zero_lt_one hS |>.trans (by norm_num))
  have hf := hkernel.Phi_bound hh u
  obtain ⟨h0,h₁,h₂,h₃⟩ := hbox u hu.le
  rcases he.layers u hu.le with ⟨hx,hy,hxx,hxy,hyy⟩|⟨hl,hr,hjet⟩|⟨hl,hr,ht,hjet⟩|⟨hx,hl,hr,hjet⟩
  · simpa [err,hx,hy,hxx,hxy,hyy] using h0
  · exact (tiny_err hA hC hF hS' (htinyA u hu hl hr) hjet (htiny hkernel hδ u hu hr)).trans
      ((mul_le_mul_of_nonneg_right hb₁ hS'.le).trans (h₁ hr))
  · have hR : 0 < K * exp S := mul_pos (zero_lt_one.trans_le hk) (exp_pos _)
    exact (side_err hX hC hD hR (hsideA u hl hu.le ht) hjet hf (hside hkernel hd u hl hu.le ht)).trans
      ((div_le_div_of_nonneg_right hb₂ (sq_nonneg _)).trans (h₂ hr ht))
  · have hR : 0 < exp S * S := by positivity
    exact (top_err hT hC hD hE hR (htopA u hl) hjet hf (htop hkernel hd u hl)).trans
      ((div_le_div_of_nonneg_right hb₃ hR.le).trans (h₃ hx hl hr))

end Weak
open Weak
variable {q : ℂ[X]} {r p : ℝ}

/-- The actual transplanted energy comparison on the plane, as a single
integrable difference rather than a difference of two divergent integrals. -/
theorem Balanced.energy_nonpos (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) :
    (∫ z, ‖∇ (trialC q r p) z‖ ^2 - ‖∇ (refC p) z‖ ^2) ≤ 0 := by
  obtain ⟨_,hK,_,hC,_,h⟩ := Weak.finite_comparison hb hp hp' hs
  exact energy_of_exhaust hb hp hp' hs hK hC h

#print axioms Balanced.energy_nonpos
end Split509
