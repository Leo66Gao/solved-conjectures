import GraphLimit
import FluxPull

open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped ContDiff Gradient NNReal ENNReal
noncomputable section
namespace Split509.Weak
variable {q : ℂ[X]} {r x s p : ℝ} {χ : Test} {h : ℂ → ℝ} {z : ℂ}

variable {k : ℕ → Test} {δ : ℕ → ℝ} {f : Test} {C : ℝ}

theorem graph_limit (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) {χ : Test} (hc : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (hp0 : (p,0) ∉ tsupport χ)
    {k : ℕ → Test} {δ : ℕ → ℝ} (hK : ∀n, Kernel (k n) (δ n)) (hd : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (∫ z, pull (green q r) (smear (k n) (cutA χ p))
      (smear (k n) (cutL χ p)) (smear (k n) (cutM χ p)) z) -
      (∫ z, pull slitGreen (smear (k n) (cutA χ p))
      (smear (k n) (cutL χ p)) (smear (k n) (cutM χ p)) z)) atTop
      (𝓝 ((∫ z, atGraph (green q r) χ z * ‖∇ (trialC q r p) z‖ ^ 2) -
      (∫ z, atGraph slitGreen χ z * ‖∇ (refC p) z‖ ^ 2))) :=
  graph_limit_of_pull hb hp hp' hs hc hk hp0 hK hd (trial_pull hb hp hp') (ref_pull hp hp')

#print axioms graph_limit
end Split509.Weak
