import FluxUpper
import WeakEnergy

open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}


lemma re_ne (p : ℝ) : ∀ᵐ z : ℂ, z.re ≠ p := by
  rw [ae_iff]
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (((measurableSet_singleton p).prod (MeasurableSet.univ (α:=ℝ))).nullMeasurableSet)
  change volume _ = ((volume:Measure ℝ).prod volume) _ at h
  rw [Measure.prod_prod,measure_singleton,zero_mul] at h
  simpa only [ne_eq,not_not,preimage,Complex.measurableEquivRealProd_apply,
    mem_prod,mem_univ,and_true,mem_singleton_iff] using h

lemma graph_diff_bound (hb : Balanced q r) {χ : ℕ → Test} (hbχ : ∀ n u, |χ n u| ≤ 1)
    (hl : ∃ C>0, ∀ n x s t, 3 ≤ |x| ∨ 3 ≤ min s t →
      |χ n (x,s)-χ n (x,t)| ≤ C * |s-t|) :
    ∃ B > (0:ℝ), ∀ n z, |atGraph (green q r) (χ n) z - atGraph slitGreen (χ n) z| ≤
      B/(1+‖z‖^2) := by
  obtain ⟨C,hC,h⟩ := hl
  obtain ⟨D,hD,hh⟩ := hb.decay
  obtain ⟨T,hT⟩ := tail_norm ((tail_green hb).eventually (eventually_ge_atTop 3))
  let R := max T (exp 3 + 1)
  have hr : 0 < R := (show 0 < exp 3 + 1 by positivity).trans_le (le_max_right _ _)
  let B := max (2*(1+R^2)) (C*D)
  refine ⟨B, (show 0 < C*D by positivity).trans_le (le_max_right _ _),?_⟩
  intro n z
  rcases le_or_gt ‖z‖ R with hz|hz
  · rw [le_div_iff₀ (by positivity)]
    have hu : |atGraph (green q r) (χ n) z - atGraph slitGreen (χ n) z| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (hbχ n _) (hbχ n _)).trans (by norm_num))
    exact (mul_le_mul hu (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) _)
      (by positivity) (by norm_num)).trans (le_max_left _ _)
  have hg := hT z ((le_max_left _ _).trans_lt hz)
  have hs : 3 ≤ slitGreen z := by
    apply exp_le_exp.mp
    linarith [(le_max_right _ _).trans_lt hz,radial_slit z]
  have hh' := hh z.re z.im
  simp only [profile, G, to_plane] at hh'
  have he : 1 + z.re^2 + z.im^2 = 1 + ‖z‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  rw [he] at hh'
  apply (h n z.re _ _ (Or.inr (le_min hg hs))).trans
  refine (mul_le_mul_of_nonneg_left hh' hC.le).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

lemma ref_radial (hp : -2 < p) (hp' : p < 2) :
    Integrable (fun z : ℂ => (1 + ‖z‖^2)⁻¹ * ‖∇ (refC p) z‖ ^ 2) := by
  obtain ⟨D,hD,h⟩ := ref_decay hp
  obtain ⟨T,hT⟩ := tail_norm (h.and (tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)))
  have hc : Continuous (fun z : ℂ => (1 + ‖z‖^2)⁻¹) := by fun_prop (disch := intro; positivity)
  have hloc := IntegrableOn.continuousOn_mul hc.continuousOn (ref_int hp hp' T)
    (isCompact_closedBall _ _)
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0:ℂ) T)]
  refine IntegrableOn.union hloc ?_
  have hi : Integrable (fun z : ℂ => (1 + ‖z‖^2)^(-(3:ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by rw [Complex.finrank_real_complex];norm_num)
  refine ((hi.const_mul (8*(2*(D+1)^2))).integrableOn (s:=(closedBall (0:ℂ) T)ᶜ)).mono'
    (hc.measurable.mul ((meas_grad _).norm.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with z hz
  obtain ⟨⟨_,_,hd⟩,hR⟩ := hT z (by simpa [mem_closedBall] using hz)
  rw [Real.norm_eq_abs]
  refine integrable_inf hR ?_
  have h1 (e : ℂ) (he : ‖e‖ ≤ 1) : ed e (refC p) z ^ 2 * ‖z‖^2 ≤ (D+1)^2 := by
    have hu := derivative_size hR (dir_log_bd (zero_lt_one.trans_le hR) he) (dir_bound hd he)
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (by positivity) hu 2
  have he : ‖∇ (refC p) z‖ ^ 2 * ‖z‖^2 ≤ 2*(D+1)^2 := by
    rw [norm_ed, add_mul, two_mul]
    exact add_le_add (h1 1 (by simp)) (h1 Complex.I (by simp))
  rw [abs_of_nonneg (by positivity : 0 ≤ (1+‖z‖^2)⁻¹ * ‖∇ (refC p) z‖^2),mul_assoc,
    inv_mul_le_iff₀ (by positivity)]
  have hu := mul_le_mul he (by nlinarith : ‖z‖ ≤ 1+‖z‖^2) (norm_nonneg _) (by positivity)
  linarith

#print axioms re_ne
#print axioms ref_radial

end Flux
namespace Weak
open scoped ContDiff
open Flux
variable {q : ℂ[X]} {r p : ℝ}

/-- The two individual energies diverge at infinity. Take the limit after
subtraction, controlling the mismatch of the graph cutoffs by quadratic
decay, with no derivative restriction at the singular point. -/
theorem physical_limit (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) {χ : ℕ → Test}
    (hc : ∀ n, ContDiff ℝ ∞ (χ n)) (hk : ∀ n, HasCompactSupport (χ n))
    (hbχ : ∀ n u, |χ n u| ≤ 1) (hl : ∃ C>0, ∀ n x s t, 3 ≤ |x| ∨ 3 ≤ min s t →
      |χ n (x,s)-χ n (x,t)| ≤ C * |s-t|)
    (ht : ∀ u, u ≠ (p,0) → Tendsto (fun n => χ n u) atTop (𝓝 1)) :
    Tendsto (fun n => (∫ z, atGraph (green q r) (χ n) z * ‖∇ (trialC q r p) z‖ ^2) -
      (∫ z, atGraph slitGreen (χ n) z * ‖∇ (refC p) z‖ ^2)) atTop
      (𝓝 (∫ z, ‖∇ (trialC q r p) z‖ ^2 - ‖∇ (refC p) z‖ ^2)) := by
  obtain ⟨B,hB,he⟩ := graph_diff_bound hb hbχ hl
  let T := fun z : ℂ => ‖∇ (trialC q r p) z‖ ^2
  let U := fun z : ℂ => ‖∇ (refC p) z‖ ^2
  let f := fun n z => atGraph (green q r) (χ n) z * T z
  let g := fun n z => atGraph slitGreen (χ n) z * U z
  have hf (n : ℕ) : Integrable (f n) :=
    (green_energy hb).weighted_int (hc n).continuous (hk n)
      (local_grad_sq_integrable (hb.trial_local hp hp' hs))
  have hg (n : ℕ) : Integrable (g n) :=
    slit_energy.weighted_int (hc n).continuous (hk n) (ref_int hp hp')
  have hd : Integrable (T-U) := hb.energy_diff_int hp hp' hs
  have hlim : Tendsto (fun n => ∫ z, (f n - g n) z) atTop (𝓝 (∫ z, (T-U) z)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => ((hf n).sub (hg n)).aestronglyMeasurable)
      (hd.norm.add ((ref_radial hp hp').const_mul B)) ?_ ?_
    · intro n
      filter_upwards with z
      have hu : 0 ≤ U z := sq_nonneg _
      have h₁ : |atGraph (green q r) (χ n) z| ≤ 1 := hbχ _ _
      have h₂ := he n z
      change ‖atGraph (green q r) (χ n) z * T z - atGraph slitGreen (χ n) z * U z‖ ≤
        ‖T z-U z‖ + B * ((1+‖z‖^2)⁻¹ * U z)
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show atGraph (green q r) (χ n) z * T z - atGraph slitGreen (χ n) z * U z =
          atGraph (green q r) (χ n) z * (T z-U z) +
          (atGraph (green q r) (χ n) z - atGraph slitGreen (χ n) z) * U z by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg hu, ← mul_assoc B, ← div_eq_mul_inv]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) h₁)
        (mul_le_mul_of_nonneg_right h₂ hu)
    filter_upwards [re_ne p] with z hz
    have hu (w : ℝ) : (z.re,w) ≠ (p,0) := fun h => hz (congrArg Prod.fst h)
    have h := ((ht _ (hu (green q r z))).mul_const (T z)).sub
        ((ht _ (hu (slitGreen z))).mul_const (U z))
    rw [one_mul,one_mul] at h
    exact h
  refine hlim.congr' ?_
  filter_upwards with n
  exact integral_sub (hf n) (hg n)

#print axioms physical_limit
end Weak
end Split509
