import GraphContinuity

open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped ContDiff Gradient NNReal ENNReal
noncomputable section
namespace Split509.Weak
variable {q : ℂ[X]} {r x s p : ℝ} {χ : Test} {h : ℂ → ℝ} {z : ℂ}

variable {k : ℕ → Test} {δ : ℕ → ℝ} {f : Test} {C : ℝ}

lemma Energy.smear_graph_dominated (hh : Energy h) (hf : HasCompactSupport f)
    (hi : Integrable f) (hB : ∀u, ‖f u‖ ≤ C)
    (hK : ∀n, Kernel (k n) (δ n)) (hd : Tendsto δ atTop (𝓝 0))
    {w : ℂ → ℝ} (hw : ∀ T, IntegrableOn w (closedBall 0 T)) :
    ∃ B : ℂ → ℝ, Integrable B ∧ ∀ n z, ‖atGraph h (smear (k n) f) z * w z‖ ≤ B z := by
  obtain ⟨T,hT⟩ := hh.smear_graph_range hf hK hd
  refine ⟨(closedBall 0 T).indicator (fun z => C * ‖w z‖),
    IntegrableOn.integrable_indicator ((hw T).norm.const_mul C) measurableSet_closedBall,?_⟩
  intro n z
  by_cases hz : z ∈ closedBall (0:ℂ) T
  · rw [indicator_of_mem hz,norm_mul]
    exact mul_le_mul_of_nonneg_right ((hK n).bound hi C hB _) (norm_nonneg _)
  rw [indicator_of_notMem hz,hT n z hz,zero_mul,norm_zero]

lemma Energy.smear_graph_lim (hh : Energy h) (hp : -2 < p) (hp' : p < 2)
    (hoff : ∀ᵐ z : ℂ, 0 < h z → h z ≠ b z.re)
    (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (hp0 : (p,0) ∉ tsupport χ)
    (hK : ∀n, Kernel (k n) (δ n)) (hd : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, pull h (smear (k n) (cutA χ p))
      (smear (k n) (cutL χ p)) (smear (k n) (cutM χ p)) z) atTop
      (𝓝 (∫ z, atGraph h χ z * pull h (Chart.A p) (Chart.L p) (Chart.M p) z)) := by
  have t := cutRaw hp hp' hc hk hp0
  obtain ⟨C,_,hb⟩ := cutBound hp hp' hc hk hp0
  obtain ⟨U,hU,bU⟩ := hh.smear_graph_dominated t.ka t.ia (fun u => (hb u).1)
    hK hd (w := 1) (fun _ => integrableOn_const measure_closedBall_lt_top.ne)
  obtain ⟨V,hV,bV⟩ := hh.smear_graph_dominated t.kl t.il (fun u => (hb u).2.1)
    hK hd hh.ed_on
  obtain ⟨W,hW,bW⟩ := hh.smear_graph_dominated t.km t.im (fun u => (hb u).2.2)
    hK hd hh.energy
  refine tendsto_integral_of_dominated_convergence (U+V+W) ?_ ((hU.add hV).add hW) ?_ ?_
  · intro n
    let j := hK n
    exact (hh.pull_int
      (smear_smooth j.smooth j.compact t.ia.locallyIntegrable).continuous (smear_compact j.compact t.ka)
      (smear_smooth j.smooth j.compact t.il.locallyIntegrable).continuous (smear_compact j.compact t.kl)
      (smear_smooth j.smooth j.compact t.im.locallyIntegrable).continuous
        (smear_compact j.compact t.km)).aestronglyMeasurable
  · intro n
    filter_upwards with z
    simp only [pull,Pi.add_apply,Pi.mul_apply]
    have ha := bU n z
    simp only [Pi.one_apply,mul_one] at ha
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ha (bV n z))) (bW n z))
  filter_upwards [off_axis_singular p,hoff] with z hx hz
  obtain ⟨hA,hM,hL⟩ := cut_cont_at hp hp' (hh.nonneg z) hx.1 hx.2 hz hc.continuous
  have a := smear_lim t.ia hK hd hA
  have d := (smear_lim t.im hK hd hM).mul_const (‖∇ h z‖ ^ 2)
  have e : Tendsto (fun n => smear (k n) (cutL χ p) (z.re,h z) * ed 1 h z) atTop
      (𝓝 (χ (z.re,h z) * Chart.L p (z.re,h z) * ed 1 h z)) := by
    rcases (hh.nonneg z).eq_or_lt with he|he
    · simp [hh.ed_zero z he.symm]
    have hh' := (smear_lim t.il hK hd (hL he)).mul_const (ed 1 h z)
    simpa only [cutL,oddExt,if_neg he.ne',if_neg he.not_gt,one_mul,
      abs_of_pos he,Pi.mul_apply] using hh'
  have ha := (a.add e).add d
  simp only [pull,Pi.add_apply,Pi.mul_apply,atGraph,mul_add,←mul_assoc]
  simpa only [cutA,cutM,evenExt,Pi.mul_apply,abs_of_nonneg (hh.nonneg z)] using ha

#print axioms Energy.smear_graph_lim
end Split509.Weak
