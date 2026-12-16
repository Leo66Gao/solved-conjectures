import FluxAxis
import RegBottom
import RegBound
import WeakRaw

open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped ContDiff Gradient NNReal ENNReal
noncomputable section
namespace Split509.Weak
variable {q : ℂ[X]} {r x s p : ℝ} {χ : Test} {h : ℂ → ℝ} {z : ℂ}


/-- The nonnegative half-plane reflected back into itself. -/
def foldY (u : Pt) : Pt := (u.1,|u.2|)

lemma foldY_cont : Continuous foldY := continuous_fst.prodMk continuous_snd.abs

lemma smooth_fold (hp : -2 < p) (hp' : p < 2) (hs : 0 ≤ s)
    (hx : x ≠ p) (he : |x| ≠ 2) (hn : 0 < s → s ≠ b x) :
    ∃ B : Test, ContDiffAt ℝ ∞ B (x,s) ∧
      ∀ᶠ u in 𝓝 ((x,s) : Pt), Chart.branch p (foldY u) = B := by
  rcases lt_or_gt_of_ne he with hi|ho
  · have hb := Chart.b_inner hi
    refine ⟨Chart.high p,(Chart.high_smooth hp hp' (show b x ≤ s by rwa [hb])
      (.inl hx)).of_le (by simp),?_⟩
    filter_upwards [continuousAt_fst.abs.eventually (gt_mem_nhds hi)] with u hu
    exact if_pos (show b u.1 ≤ |u.2| by rw [Chart.b_inner hu];exact abs_nonneg _)
  have heq : s ≠ b x := fun h => hn (h.symm ▸ Chart.b_pos ho) h
  have hc : Continuous (fun u : Pt => b u.1) := b_continuous.comp continuous_fst
  rcases heq.lt_or_gt with hl|hu
  · refine ⟨Chart.low p,Chart.low_smooth hp hp' ho.le s,?_⟩
    have hh : |s| < b x := by rwa [abs_of_nonneg hs]
    filter_upwards [continuousAt_snd.abs.eventually_lt hc.continuousAt hh] with u hu
    exact if_neg hu.not_ge
  refine ⟨Chart.high p,(Chart.high_smooth hp hp' hu.le (.inl hx)).of_le (by simp),?_⟩
  have hh : b x < |s| := by rwa [abs_of_nonneg hs]
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_snd.abs hh] with u hv
  exact if_pos hv.le

lemma cut_cont_at (hp : -2 < p) (hp' : p < 2) (hs : 0 ≤ s)
    (hx : x ≠ p) (he : |x| ≠ 2) (hn : 0 < s → s ≠ b x) (hc : Continuous χ) :
    ContinuousAt (cutA χ p) (x,s) ∧ ContinuousAt (cutM χ p) (x,s) ∧
      (0 < s → ContinuousAt (cutL χ p) (x,s)) := by
  obtain ⟨B,hB,hb⟩ := smooth_fold hp hp' hs hx he hn
  have hf : ContinuousAt (fderiv ℝ B) (foldY (x,s)) := by
    simpa [foldY,abs_of_nonneg hs] using hB.continuousAt_fderiv (by simp)
  have hD : ContinuousAt (fun u => fderiv ℝ (Chart.branch p (foldY u)) (foldY u)) (x,s) := by
    refine (hf.comp foldY_cont.continuousAt).congr ?_
    filter_upwards [hb] with u hu
    simp [hu]
  have hX := hD.clm_apply (continuousAt_const (y := ((1,0) : Pt)))
  have hY := hD.clm_apply (continuousAt_const (y := ((0,1) : Pt)))
  have ht := (hc.comp foldY_cont).continuousAt (x := (x,s))
  refine ⟨ht.mul (hX.pow 2),ht.mul (hY.pow 2),fun ht' => ?_⟩
  refine (ht.mul (((continuousAt_const (y := (2:ℝ))).mul hX).mul hY)).congr ?_
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds ht')] with u hu
  simp only [Function.comp_apply,cutL,oddExt,if_neg hu.ne',if_neg hu.not_gt,
    one_mul,Pi.mul_apply,Chart.L,dx,ds,foldY]

lemma off_axis_singular (p : ℝ) : ∀ᵐ z : ℂ, z.re ≠ p ∧ |z.re| ≠ 2 := by
  have hh (t : ℝ) : ∀ᵐ z : ℂ, z.re ≠ t := by
    rw [ae_iff]
    have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
      (((measurableSet_singleton t).prod MeasurableSet.univ).nullMeasurableSet)
    change volume _ = ((volume:Measure ℝ).prod volume) _ at h
    rw [Measure.prod_prod,measure_singleton,zero_mul] at h
    simpa only [ne_eq,not_not,preimage,Complex.measurableEquivRealProd_apply,
      mem_prod,mem_univ,and_true,mem_singleton_iff] using h
  filter_upwards [hh p,hh 2,hh (-2)] with z hz h₁ h₂
  exact ⟨hz,by rcases abs_choice z.re with h|h <;> rw [h] <;> grind⟩

lemma off_slit_seam : ∀ᵐ z : ℂ, 0 < slitGreen z → slitGreen z ≠ b z.re := by
  filter_upwards [im_ne_zero] with z hz
  intro _ he
  have h : G z.re z.im = G z.re 0 := by simpa [G,b,to_plane] using he
  have hh := height_of_G z.re z.im
  rw [h,height_of_G,abs_zero] at hh
  exact hz (abs_eq_zero.mp hh.symm)

variable {k : ℕ → Test} {δ : ℕ → ℝ} {f l : Test}

lemma Kernel.support_smear {k : Test} {δ X : ℝ} (hk : Kernel k δ)
    (hX : ∀ u ∈ tsupport f, ‖u‖ ≤ X) {u : Pt} (hu : X+δ < ‖u‖) : smear k f u = 0 := by
  rw [smear_shift]
  refine integral_eq_zero_of_ae ?_
  filter_upwards with v
  by_cases hv : δ ≤ ‖v‖
  · simp [hk.support _ hv]
  by_cases hf : f (u-v) = 0
  · simp [hf]
  have ht := norm_sub_norm_le u v
  linarith [hX (u-v) (subset_tsupport _ hf)]

lemma Energy.smear_graph_range (hh : Energy h) (hf : HasCompactSupport f)
    (hK : ∀n, Kernel (k n) (δ n)) (hd : Tendsto δ atTop (𝓝 0)) :
    ∃ T : ℝ, ∀ n z, z ∉ closedBall (0:ℂ) T → atGraph h (smear (k n) f) z = 0 := by
  obtain ⟨X,hX⟩ := hf.isCompact.isBounded.exists_norm_le
  obtain ⟨D,hD⟩ := hd.bddAbove_range
  obtain ⟨Y,hY⟩ := hh.growth.large (X+D)
  refine ⟨X+D+Y,fun n z hz => (hK n).support_smear hX ?_⟩
  have hb : δ n ≤ D := hD (mem_range_self n)
  by_contra! hu
  have hl := hu.trans (add_le_add_right hb X)
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hl
  have ht : planeOf h z.re z.im ≤ X+D := by
    rw [planeOf,to_plane]
    exact (le_abs_self _).trans hl.2
  exact hz (mem_closedBall.mpr (by rw [dist_zero_right]; exact
    (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hl.1 (hY _ _ ht))))

#print axioms cut_cont_at
#print axioms Energy.smear_graph_range
end Split509.Weak
