import WeakMask
import LocalEnergy
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

/-- The two examples differ radically in boundary regularity; these four
properties suffice for taking limits in the quadratic form. -/
structure Energy (h : ℂ → ℝ) : Prop extends OffH h where
  growth : VerticalGrowth (planeOf h)
  energy : ∀ T : ℝ, IntegrableOn (fun z : ℂ => ‖∇ h z‖ ^ 2) (closedBall 0 T)

variable {h f : ℂ → ℝ} {B : Test} {q : ℂ[X]} {r : ℝ}

theorem green_energy (hb : Balanced q r) : Energy (green q r) :=
  ⟨green_off hb.radius,profile_growth hb.degree hb.radius,hb.green_int⟩

theorem slit_energy : Energy slitGreen := ⟨slit_off,G_growth,slit_int⟩

lemma Energy.nonneg (hh : Energy h) (z : ℂ) : 0 ≤ h z := by
  simpa only [planeOf,to_plane] using hh.growth.nonneg z.re z.im

lemma Energy.ed_zero (hh : Energy h) (z : ℂ) (hz : h z = 0) (e : ℂ) : ed e h z = 0 := by
  have hm : IsLocalMin h z :=
    Eventually.of_forall fun x => hz.le.trans (hh.nonneg x)
  rw [ed,hm.fderiv_eq_zero];rfl

lemma Energy.sq_zero (hh : Energy h) (z : ℂ) (hz : h z = 0) : ‖∇ h z‖ ^ 2 = 0 := by
  simp [norm_ed,hh.ed_zero z hz]

lemma Energy.ed_on (hh : Energy h) (T : ℝ) :
    IntegrableOn (ed 1 h) (closedBall 0 T) := by
  have hc : IntegrableOn (fun _ : ℂ => (1:ℝ)) (closedBall 0 T) :=
    integrableOn_const measure_closedBall_lt_top.ne
  apply (hc.add (hh.energy T)).mono' (ed_meas _ _).aestronglyMeasurable
  filter_upwards with z
  rw [Pi.add_apply,Real.norm_eq_abs,norm_ed]
  nlinarith [sq_abs (ed 1 h z),sq_nonneg (|ed 1 h z| - 1),sq_nonneg (ed Complex.I h z)]

lemma Energy.weighted_int (hh : Energy h) (hB : Continuous B) (hk : HasCompactSupport B)
    (hi : ∀ T : ℝ, IntegrableOn f (closedBall 0 T)) :
    Integrable (atGraph h B * f) := by
  obtain ⟨X,hX⟩ := hk.isCompact.isBounded.exists_norm_le
  obtain ⟨Y,hY⟩ := hh.growth.large X
  have hc : Continuous (atGraph h B) := hB.comp (Complex.continuous_re.prodMk hh.cont)
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := closedBall (0:ℂ) (X+Y))
  · exact IntegrableOn.continuousOn_mul hc.continuousOn (hi (X+Y)) (isCompact_closedBall _ _)
  intro z hz
  rw [Pi.mul_apply]
  suffices he : atGraph h B z = 0 by rw [he,zero_mul]
  by_contra hn
  have hl := hX (z.re,h z) (subset_tsupport _ hn)
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hl
  have hu : planeOf h z.re z.im ≤ X := by
    rw [planeOf,to_plane]
    exact (le_abs_self _).trans hl.2
  exact hz (mem_closedBall.mpr (by rw [dist_zero_right]; exact
    (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hl.1 (hY _ _ hu))))

lemma Energy.weighted_lim (hh : Energy h) (hB : ContDiff ℝ ∞ B) (hk : HasCompactSupport B)
    (hi : ∀ T : ℝ, IntegrableOn f (closedBall 0 T)) (h0 : ∀ z, h z = 0 → f z = 0) :
    Tendsto (fun n => ∫ z, (atGraph h (mask n B) * f) z) atTop
      (𝓝 (∫ z, (atGraph h B * f) z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖(atGraph h B * f) z‖)
    (fun n => (hh.weighted_int (mask_smooth n hB).continuous
      (mask_compact n hk) hi).aestronglyMeasurable) (hh.weighted_int hB.continuous hk hi).norm ?_ ?_
  · intro n
    filter_upwards with z
    rw [Pi.mul_apply,Pi.mul_apply,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (mask_bound _ _ _) (norm_nonneg _)
  filter_upwards with z
  rcases (hh.nonneg z).eq_or_lt with hz|hz
  · simp [h0 z hz.symm]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [mask_eventually B (z.re,h z) hz] with n he
  simp [atGraph,he]

/-- Pullback of a tensor with entries A,L/2,M. -/
def pull (h : ℂ → ℝ) (A L M : Test) : ℂ → ℝ :=
  atGraph h A + atGraph h L * ed 1 h + atGraph h M * (fun z => ‖∇ h z‖ ^ 2)

lemma Energy.graph_int (hh : Energy h) (hB : Continuous B) (hk : HasCompactSupport B) :
    Integrable (atGraph h B) := by
  simpa using hh.weighted_int hB hk (f := 1) (fun _ => integrableOn_const measure_closedBall_lt_top.ne)

variable {A L M : Test}

lemma Energy.pull_int (hh : Energy h) (hA : Continuous A) (ha : HasCompactSupport A)
    (hL : Continuous L) (hl : HasCompactSupport L) (hM : Continuous M)
    (hm : HasCompactSupport M) : Integrable (pull h A L M) :=
  ((hh.graph_int hA ha).add (hh.weighted_int hL hl hh.ed_on)).add (hh.weighted_int hM hm hh.energy)

lemma Energy.pull_lim (hh : Energy h) (hA : Continuous A) (ha : HasCompactSupport A)
    (hL : ContDiff ℝ ∞ L) (hl : HasCompactSupport L) (hM : ContDiff ℝ ∞ M)
    (hm : HasCompactSupport M) :
    Tendsto (fun n => ∫ z, pull h A (mask n L) (mask n M) z) atTop
      (𝓝 (∫ z, pull h A L M z)) := by
  have he {l m : Test} (h₁ : Continuous l) (h₂ : HasCompactSupport l)
      (h₃ : Continuous m) (h₄ : HasCompactSupport m) :
      (∫ z, pull h A l m z) = (∫ z, atGraph h A z) +
        (∫ z, (atGraph h l * ed 1 h) z) + (∫ z, (atGraph h m * (fun z => ‖∇ h z‖ ^ 2)) z) := by
    have i₁ := hh.graph_int hA ha
    have i₂ := hh.weighted_int h₁ h₂ hh.ed_on
    have i₃ := hh.weighted_int h₃ h₄ hh.energy
    rw [pull,integral_add' (i₁.add i₂) i₃,integral_add' i₁ i₂]
  simp only [he hL.continuous hl hM.continuous hm,
    he (mask_smooth _ hL).continuous (mask_compact _ hl)
      (mask_smooth _ hM).continuous (mask_compact _ hm)]
  exact (tendsto_const_nhds.add
    (hh.weighted_lim hL hl hh.ed_on (fun z hz => hh.ed_zero z hz 1))).add
      (hh.weighted_lim hM hm hh.energy hh.sq_zero)

end Weak
#print axioms Weak.Energy.pull_lim
#print axioms Weak.green_energy
#print axioms Weak.slit_energy
end Split509
