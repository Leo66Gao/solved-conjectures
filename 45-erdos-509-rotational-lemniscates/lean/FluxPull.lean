import FluxLimit
import RegCoeff
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}


lemma local_diff_ae {f : ℂ → ℝ} (hf : LocallyLipschitz f) :
    ∀ᵐ z : ℂ, DifferentiableAt ℝ f z := by
  have h (n : ℕ) : ∀ᵐ z : ℂ, ‖z‖ < n → DifferentiableAt ℝ f z := by
    obtain ⟨L,hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0:ℂ) n)
    obtain ⟨v,hv,heq⟩ := hL.extend_real
    filter_upwards [hv.ae_differentiableAt (μ := volume)] with z hz
    intro ht
    apply hz.congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds ht)] with w hw
    exact heq (by rw [Metric.mem_closedBall,dist_zero_right];exact hw.le)
  filter_upwards [ae_all_iff.mpr h] with z hz
  obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
  exact hz n hn

lemma pull_point {h v : ℂ → ℝ} (hh : DifferentiableAt ℝ h z)
    (hf : DifferentiableAt ℝ (Chart.branch p (z.re,h z)) (z.re,h z))
    (he : v =ᶠ[𝓝 z] atGraph h (Chart.branch p (z.re,h z))) :
    pull h (Chart.A p) (Chart.L p) (Chart.M p) z = ‖∇ v z‖ ^2 := by
  rw [he.gradient_eq, norm_ed, ed_graph_diff 1 hf hh, ed_graph_diff Complex.I hf hh,
    Complex.one_re,Complex.I_re]
  simp only [pull,Pi.add_apply,Pi.mul_apply,atGraph,Chart.A,Chart.L,Chart.M,norm_ed]
  ring

lemma slit_point (hp : -2 < p) (hp' : p < 2) (hz : z.im ≠ 0) :
    pull slitGreen (Chart.A p) (Chart.L p) (Chart.M p) z = ‖∇ (refC p) z‖ ^2 := by
  have he (w : ℂ) : b w.re ≤ slitGreen w := by
    have hu : b w.re ≤ G w.re w.im := vertical_mono (by simp) _
    rwa [G,to_plane] at hu
  have hh : z ∉ slit := fun h => hz h.1
  apply pull_point ((slit_harmonic hh).1.differentiableAt (by simp))
  · simp only [Chart.branch,if_pos (he z)]
    exact (Chart.high_smooth hp hp' (he z) (.inr (mt (slit_zero z).mp hh))).differentiableAt (by simp)
  · simp only [Chart.branch,if_pos (he z)]
    filter_upwards with w
    have ht := transplant_slit p w.re w.im
    rw [G,to_plane,U_is_slit hp,to_plane,Chart.F_high hp hp' (he w)] at ht
    exact ht.symm

lemma trial_point (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hd : DifferentiableAt ℝ (green q r) z) (hx : z.re ≠ p) (hx' : |z.re| ≠ 2)
    (hseam : 0 < green q r z → green q r z ≠ b z.re) :
    pull (green q r) (Chart.A p) (Chart.L p) (Chart.M p) z = ‖∇ (trialC q r p) z‖ ^2 := by
  have hn := (green_energy hb).nonneg
  have hb0 {x : ℝ} (h : |x| ≤ 2) : b x = 0 := (slit_zero _).mpr (by simp [slit,h])
  have hg := green_continuous q hb.radius
  have ha := b_continuous.comp Complex.continuous_re
  rcases le_or_gt (b z.re) (green q r z) with he|he
  · have hh : ∀ᶠ w : ℂ in 𝓝 z, b w.re ≤ green q r w := by
      rcases lt_or_eq_of_le he with h|h
      · exact (ha.continuousAt.eventually_lt hg.continuousAt h).mono (fun _ hw => hw.le)
      have hi : |z.re| < 2 := lt_of_not_ge (fun ht =>
        hseam ((Chart.b_pos (ht.lt_of_ne hx'.symm)).trans_eq h) h.symm)
      filter_upwards [Complex.continuous_re.abs.continuousAt.eventually (gt_mem_nhds hi)] with w hw
      rw [hb0 hw.le]
      exact hn w
    refine pull_point hd ?_ ?_
    · simp only [Chart.branch,if_pos he]
      exact (Chart.high_smooth hp hp' he (.inl hx)).differentiableAt (by simp)
    · simp only [Chart.branch,if_pos he]
      filter_upwards [hh] with w hw
      exact Chart.F_high hp hp' hw
  · have hh : ∀ᶠ w : ℂ in 𝓝 z, green q r w < b w.re :=
      hg.continuousAt.eventually_lt ha.continuousAt he
    have hs (w : ℂ) (hw : green q r w < b w.re) : 2 ≤ |w.re| := by
      by_contra! h
      rw [hb0 h.le] at hw
      exact (hn w).not_gt hw
    refine pull_point hd ?_ ?_
    · simp only [Chart.branch,if_neg he.not_ge]
      exact (Chart.low_smooth hp hp' (hs z he) _).differentiableAt (by simp)
    · simp only [Chart.branch,if_neg he.not_ge]
      filter_upwards [hh] with w hw
      exact Chart.F_low hp hp' (hs w hw) (hn w) hw.le

end Flux
namespace Weak
open Flux
variable {q : ℂ[X]} {r p : ℝ}

theorem trial_pull (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2) :
    pull (green q r) (Chart.A p) (Chart.L p) (Chart.M p) =ᵐ[volume]
      fun z => ‖∇ (trialC q r p) z‖ ^ 2 := by
  filter_upwards [local_diff_ae (green_local_lipschitz q hb.radius),re_ne p,re_ne 2,re_ne (-2),
    off_seam hb b_continuous] with z hd hz h₁ h₂ hs
  exact trial_point hb hp hp' hd hz (by rw [ne_eq,abs_eq (by norm_num : (0:ℝ) ≤ 2)]; tauto) hs

theorem ref_pull (hp : -2 < p) (hp' : p < 2) :
    pull slitGreen (Chart.A p) (Chart.L p) (Chart.M p) =ᵐ[volume]
      fun z => ‖∇ (refC p) z‖ ^ 2 := by
  filter_upwards [im_ne_zero] with z hz
  exact slit_point hp hp' hz

#print axioms trial_pull
#print axioms ref_pull
end Weak
end Split509
