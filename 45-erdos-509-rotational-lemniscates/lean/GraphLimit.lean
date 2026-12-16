import GraphDominated

open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped ContDiff Gradient NNReal ENNReal
noncomputable section
namespace Split509.Weak
variable {q : ℂ[X]} {r x s p : ℝ} {χ : Test} {h : ℂ → ℝ} {z : ℂ}

variable {k : ℕ → Test} {δ : ℕ → ℝ} {f : Test} {C : ℝ}

lemma Energy.smear_graph_pull (hh : Energy h) (hp : -2 < p) (hp' : p < 2)
    (hoff : ∀ᵐ z : ℂ, 0 < h z → h z ≠ b z.re)
    (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (hp0 : (p,0) ∉ tsupport χ)
    (hK : ∀n, Kernel (k n) (δ n)) (hd : Tendsto δ atTop (𝓝 0)) {U : ℂ → ℝ}
    (hU : pull h (Chart.A p) (Chart.L p) (Chart.M p) =ᵐ[volume] U) :
    Tendsto (fun n => ∫ z, pull h (smear (k n) (cutA χ p))
      (smear (k n) (cutL χ p)) (smear (k n) (cutM χ p)) z) atTop
      (𝓝 (∫ z, atGraph h χ z * U z)) := by
  have he : (∫ z, atGraph h χ z * U z) =
      (∫ z, atGraph h χ z * pull h (Chart.A p) (Chart.L p) (Chart.M p) z) := by
    refine integral_congr_ae ?_
    filter_upwards [hU] with z hz
    rw [hz]
  rw [he]
  exact hh.smear_graph_lim hp hp' hoff hc hk hp0 hK hd

theorem graph_limit_of_pull (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (_hs : StarInput (profile q r) p) {χ : Test} (hc : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (hp0 : (p,0) ∉ tsupport χ)
    {k : ℕ → Test} {δ : ℕ → ℝ} (hK : ∀n, Kernel (k n) (δ n)) (hd : Tendsto δ atTop (𝓝 0))
    (ht : pull (green q r) (Chart.A p) (Chart.L p) (Chart.M p) =ᵐ[volume]
      fun z => ‖∇ (trialC q r p) z‖ ^ 2)
    (hu : pull slitGreen (Chart.A p) (Chart.L p) (Chart.M p) =ᵐ[volume]
      fun z => ‖∇ (refC p) z‖ ^ 2) :
    Tendsto (fun n => (∫ z, pull (green q r) (smear (k n) (cutA χ p))
      (smear (k n) (cutL χ p)) (smear (k n) (cutM χ p)) z) -
      (∫ z, pull slitGreen (smear (k n) (cutA χ p))
      (smear (k n) (cutL χ p)) (smear (k n) (cutM χ p)) z)) atTop
      (𝓝 ((∫ z, atGraph (green q r) χ z * ‖∇ (trialC q r p) z‖ ^ 2) -
      (∫ z, atGraph slitGreen χ z * ‖∇ (refC p) z‖ ^ 2))) :=
  ((green_energy hb).smear_graph_pull hp hp' (Flux.off_seam hb b_continuous)
    hc hk hp0 hK hd ht).sub (slit_energy.smear_graph_pull hp hp' off_slit_seam hc hk hp0 hK hd hu)

#print axioms graph_limit_of_pull
end Split509.Weak
