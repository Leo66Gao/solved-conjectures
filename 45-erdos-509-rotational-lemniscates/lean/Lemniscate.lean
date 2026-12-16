import Cover
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Complex.JensenFormula

open Polynomial Set Filter Topology Metric Real MeasureTheory Bornology InnerProductSpace
open MeromorphicOn
noncomputable section
namespace Split509

/-- K(q,r) has height r^n, for n the degree of q. -/
def body (q : ℂ[X]) (r : ℝ) : Set ℂ := {z | ‖q.eval z‖ ≤ r ^ q.natDegree}

/-- The zero extension uses the maximum *before* taking the logarithm. -/
def green (q : ℂ[X]) (r : ℝ) (z : ℂ) : ℝ :=
  (q.natDegree : ℝ)⁻¹ * (log (max (r ^ q.natDegree) ‖q.eval z‖) - log (r ^ q.natDegree))

variable {q : ℂ[X]} {r : ℝ} {z : ℂ}

lemma body_compact (hn : q.natDegree ≠ 0) (r : ℝ) : IsCompact (body q r) := by
  have hd := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)
  simpa [body, preimage, closedBall, dist_zero_right] using
    (q.isProperMap_eval hd).isCompact_preimage (isCompact_closedBall (0 : ℂ) (r^q.natDegree))

lemma green_zero (h : z ∈ body q r) : green q r z = 0 := by
  simp [green, max_eq_left (show ‖q.eval z‖ ≤ r^q.natDegree from h)]

lemma green_pos (hn : q.natDegree ≠ 0) (hr : 0 < r) (hz : z ∉ body q r) :
    0 < green q r z := by
  have hu : r^q.natDegree < ‖q.eval z‖ := lt_of_not_ge hz
  have hn' : 0 < (q.natDegree : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold green
  rw [max_eq_right hu.le]
  exact mul_pos (inv_pos.mpr hn') (sub_pos.mpr (Real.log_lt_log (by positivity) hu))

lemma green_continuous (q : ℂ[X]) (hr : 0 < r) : Continuous (green q r) := by
  have hp (x : ℂ) : 0 < max (r^q.natDegree) ‖q.eval x‖ :=
    lt_of_lt_of_le (pow_pos hr _) (le_max_left _ _)
  exact continuous_const.mul (((continuous_const.max q.continuous.norm).log
    (fun x => (hp x).ne')).sub continuous_const)

lemma green_harmonic (hr : 0 < r) (hz : z ∉ body q r) : HarmonicAt (green q r) z := by
  have hu : r^q.natDegree < ‖q.eval z‖ := lt_of_not_ge hz
  have hm := (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q z (mem_univ _)).harmonicAt_log_norm
    (norm_pos_iff.mp ((pow_pos hr _).trans hu))
  apply (harmonicAt_congr_nhds (f₁ := green q r) _).mpr
    ((hm.sub (harmonicAt_const (Real.log (r^q.natDegree)))).const_smul
      (c := (q.natDegree : ℝ)⁻¹))
  filter_upwards [q.continuous.norm.continuousAt.eventually (lt_mem_nhds hu)] with x hx
  simp [green, max_eq_right (le_of_lt (show r^q.natDegree < ‖q.eval x‖ from hx))]

/-- Jensen's formula on disks that may contain zeros. -/
theorem polynomial_log_submean (h : q.eval z ≠ 0) {R : ℝ} (hR : 0 < R) :
    log ‖q.eval z‖ ≤ circleAverage (fun w => log ‖q.eval w‖) z R := by
  have ha : AnalyticOnNhd ℂ q.eval (closedBall z |R|) :=
    (AnalyticOnNhd.eval_polynomial q).mono (subset_univ _)
  rw [ha.circleAverage_log_norm hR.ne' h]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro u
  by_cases hu : u ∈ closedBall z |R|
  · by_cases he : u = z
    · subst u
      simp [ha.divisor_apply, (ha z (by simp)).analyticOrderAt_eq_zero.mpr h]
    apply mul_nonneg (by exact_mod_cast ha.divisor_nonneg u)
    apply Real.log_nonneg
    rw [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))), one_mul]
    simpa [mem_closedBall, abs_of_pos hR, dist_eq_norm'] using hu
  · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem, hu]

/-- Submean on every circle, including those meeting the level. -/
theorem green_submean (hr : 0 < r) (q : ℂ[X]) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    green q r z ≤ circleAverage (green q r) z R := by
  let L : ℂ → ℝ := fun w => log (max (r^q.natDegree) ‖q.eval w‖)
  have hc : Continuous L := (continuous_const.max q.continuous.norm).log
    (fun w => (lt_of_lt_of_le (pow_pos hr _) (le_max_left _ _)).ne')
  have hi : CircleIntegrable L z R := hc.continuousOn.circleIntegrable hR.le
  have hl : L z ≤ circleAverage L z R := by
    by_cases hz : ‖q.eval z‖ ≤ r^q.natDegree
    · calc
        L z = circleAverage (fun _ => log (r^q.natDegree)) z R := by
          simp [circleAverage_const, L, max_eq_left hz]
        _ ≤ _ := circleAverage_mono (circleIntegrable_const _ _ _) hi
          (fun _ _ => log_le_log (by positivity) (le_max_left _ _))
    · have hq : q.eval z ≠ 0 := norm_pos_iff.mp ((pow_pos hr _).trans (lt_of_not_ge hz))
      have ha := (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q).mono
        (subset_univ (sphere z |R|))
      -- Remove the finite exceptional set where Lean evaluates log 0 as zero.
      have hu := polynomial_log_submean hq hR
      have hzero : ∀ᶠ w in codiscreteWithin (sphere z |R|), q.eval w ≠ 0 := by
        apply Filter.Eventually.filter_mono (codiscreteWithin_mono (subset_univ _))
        exact (finite_setOfPred_isRoot (show q ≠ 0 from fun e => hq (by simp [e]))).compl_mem_codiscrete
      have he : L z = log ‖q.eval z‖ := by simp [L, max_eq_right (le_of_not_ge hz)]
      rw [he]
      apply hu.trans
      let F : ℂ → ℝ := fun w => min (log ‖q.eval w‖) (L w)
      have hEq : (fun w => log ‖q.eval w‖) =ᶠ[codiscreteWithin (sphere z |R|)] F := by
        filter_upwards [hzero] with w hw
        exact (min_eq_left (Real.log_le_log (norm_pos_iff.mpr hw) (le_max_right _ _))).symm
      rw [circleAverage_congr_codiscreteWithin hEq hR.ne']
      apply circleAverage_mono _ hi (fun _ _ => min_le_right _ _)
      exact CircleIntegrable.congr_codiscreteWithin hEq ha.meromorphicOn.circleIntegrable_log_norm
  change (q.natDegree : ℝ)⁻¹ * (L z - log (r^q.natDegree)) ≤
    circleAverage ((q.natDegree : ℝ)⁻¹ • (L - (fun _ => log (r^q.natDegree)))) z R
  rw [circleAverage_smul, circleAverage_sub hi (circleIntegrable_const _ _ _),
    circleAverage_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub hl le_rfl) (by positivity)

/-- Normalization at infinity fixes the capacity scale independently of the zero set. -/
theorem green_infinity (hm : q.Monic) (hn : q.natDegree ≠ 0) (hr : 0 < r) :
    Tendsto (fun w => green q r w - Real.log ‖w‖) (cobounded ℂ) (𝓝 (-Real.log r)) := by
  have hw : ∀ᶠ w : ℂ in cobounded ℂ, 0 < ‖w‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)
  have he : Tendsto (fun w => q.eval w / w^q.natDegree) (cobounded ℂ) (𝓝 1) := by
    apply (Asymptotics.isEquivalent_iff_tendsto_one (u := q.eval)
      (v := fun w => w^q.natDegree) (hw.mono fun w h => pow_ne_zero _ (norm_pos_iff.mp h))).mp
    simpa [hm.leadingCoeff] using (isEquivalent_cobounded_leading_monomial (P := q))
  have hs : Tendsto (fun w => Real.log ‖q.eval w / w^q.natDegree‖)
      (cobounded ℂ) (𝓝 0) := by simpa using he.norm.log (by simp)
  have hd : 0 < q.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)
  have hq := (q.tendsto_norm_atTop hd tendsto_norm_cobounded_atTop).eventually
    (eventually_gt_atTop (r ^ q.natDegree))
  have hN : (q.natDegree : ℝ) ≠ 0 := by exact_mod_cast hn
  have ht := (hs.const_mul (q.natDegree : ℝ)⁻¹).sub_const (Real.log r)
  rw [mul_zero, zero_sub] at ht
  apply ht.congr'
  filter_upwards [hw, hq] with w hw' hq'
  have hp := (pow_pos hr _).trans hq'
  rw [norm_div, norm_pow, Real.log_div hp.ne' (pow_pos hw' _).ne',
    Real.log_pow, green, max_eq_right hq'.le, Real.log_pow]
  field_simp
  ring

end Split509
