import WeakHarmonic
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509


namespace Weak
abbrev Test := ℝ × ℝ → ℝ

/-- Only use harmonicity away from the zero set. No C¹ boundary is needed. -/
structure OffH (h : ℂ → ℝ) : Prop where
  cont : Continuous h
  harmonic : ∀ z, h z ≠ 0 → HarmonicAt h z

lemma green_off {q : ℂ[X]} {r : ℝ} (hr : 0 < r) : OffH (green q r) :=
  ⟨green_continuous q hr,fun _ hn => green_harmonic hr (fun h => hn (green_zero h))⟩

lemma slit_off : OffH slitGreen :=
  ⟨slit_continuous,fun _ hn => slit_harmonic (fun h => hn ((slit_zero _).mpr h))⟩

def Flat (B : Test) : Prop := ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℝ × ℝ, u.2 < ε → B u = 0

def Horiz (B : Test) : Prop := ∃ X : ℝ, ∀ u : ℝ × ℝ, X < |u.1| → B u = 0

def atGraph (h : ℂ → ℝ) (B : Test) (z : ℂ) : ℝ := B (z.re,h z)

variable {B : Test} {h : ℂ → ℝ} {z : ℂ} {χ : ℝ → ℝ}

lemma Flat.ev (hB : Flat B) (u : ℝ × ℝ) (hu : u.2 = 0) : B =ᶠ[𝓝 u] 0 := by
  obtain ⟨ε,hε,he⟩ := hB
  have hh : u.2 < ε := hu ▸ hε
  filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hh)] with t ht
  exact he t ht

lemma Flat.d (hB : Flat B) (v : ℝ × ℝ) : Flat (fun u => fderiv ℝ B u v) := by
  obtain ⟨ε,hε,he⟩ := hB
  refine ⟨ε,hε,?_⟩
  intro u hu
  have h' : u ∉ tsupport B := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hu)] with t ht
    exact he t ht
  dsimp only
  rw [fderiv_of_notMem_tsupport ℝ h']; rfl

lemma Horiz.d (hB : Horiz B) (v : ℝ × ℝ) : Horiz (fun u => fderiv ℝ B u v) := by
  obtain ⟨X,he⟩ := hB
  refine ⟨X,?_⟩
  intro u hu
  have h' : u ∉ tsupport B := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [continuous_fst.abs.continuousAt.eventually (lt_mem_nhds hu)] with t ht
    exact he t ht
  dsimp only
  rw [fderiv_of_notMem_tsupport ℝ h']; rfl

lemma Flat.evGraph (hB : Flat B) (hh : OffH h) (hz : h z = 0) :
    atGraph h B =ᶠ[𝓝 z] 0 :=
  (hB.ev (z.re,h z) hz).comp_tendsto
    ((Complex.continuous_re.prodMk hh.cont).tendsto z)

lemma smoothGraph (hB : ContDiff ℝ 1 B) (h0 : Flat B) (hh : OffH h) :
    ContDiff ℝ 1 (atGraph h B) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : h z = 0
  · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (h0.evGraph hh hz)
  exact hB.contDiffAt.comp z
    (Complex.reCLM.contDiff.contDiffAt.prodMk ((hh.harmonic _ hz).1.of_le (by norm_num)))

lemma ed_graph_diff (e : ℂ) (hB : DifferentiableAt ℝ B (z.re,h z))
    (hh : DifferentiableAt ℝ h z) :
    ed e (atGraph h B) z = dx B (z.re,h z) * e.re + ds B (z.re,h z) * ed e h z := by
  have h' := Complex.reCLM.hasFDerivAt.prodMk hh.hasFDerivAt
  have h'' : HasFDerivAt (atGraph h B)
      ((fderiv ℝ B (z.re,h z)).comp (Complex.reCLM.prod (fderiv ℝ h z))) z :=
    hB.hasFDerivAt.comp z h'
  rw [ed,h''.fderiv]
  change fderiv ℝ B (z.re,h z) (e.re,ed e h z) = _
  rw [show (e.re,ed e h z) = e.re • ((1,0) : ℝ × ℝ) + ed e h z • ((0,1) : ℝ × ℝ)
    by ext <;> simp,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  unfold dx ds; ring

lemma ed_graph (e : ℂ) (hB : ContDiff ℝ 1 B) (h0 : Flat B) (hh : OffH h) (z : ℂ) :
    ed e (atGraph h B) z = atGraph h (dx B) z * e.re + atGraph h (ds B) z * ed e h z := by
  by_cases hz : h z = 0
  · have hn := notMem_tsupport_iff_eventuallyEq.mpr (h0.evGraph hh hz)
    have hn' := notMem_tsupport_iff_eventuallyEq.mpr (h0.ev (z.re,h z) hz)
    simp only [ed,fderiv_of_notMem_tsupport ℝ hn,atGraph,dx,ds,
      fderiv_of_notMem_tsupport ℝ hn',zero_apply,zero_mul,add_zero]
  · exact ed_graph_diff e (hB.differentiable one_ne_zero _)
      ((hh.harmonic _ hz).1.differentiableAt (by norm_num))

lemma dxds (hB : ContDiff ℝ 2 B) : dx (ds B) = ds (dx B) := by
  ext u
  have hf := (hB.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero u
  have ht (a b : ℝ × ℝ) :
      fderiv ℝ (fun t => fderiv ℝ B t a) u b = fderiv ℝ (fderiv ℝ B) u b a := by
    change fderiv ℝ (fun t => fderiv ℝ B t ((fun _ : ℝ × ℝ => a) t)) u b = _
    rw [fderiv_clm_apply hf (differentiableAt_const a)]
    simp
  unfold dx ds
  rw [ht,ht]
  exact (hB.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

def vertical (χ : ℝ → ℝ) (z : ℂ) : ℝ := χ z.im

lemma ed_vertical (e : ℂ) (hc : ContDiff ℝ 1 χ) (z : ℂ) :
    ed e (vertical χ) z = vertical (deriv χ) z * e.im := by
  have hD : HasFDerivAt (vertical χ) (deriv χ z.im • Complex.imCLM) z :=
    (hc.differentiable one_ne_zero z.im).hasDerivAt.comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  rw [ed,hD.fderiv]; rfl

lemma vG_compact (hh : Horiz B) (hc : HasCompactSupport χ) (h : ℂ → ℝ) :
    HasCompactSupport (vertical χ * atGraph h B) := by
  obtain ⟨X,hX⟩ := hh
  obtain ⟨Y,hY⟩ := hc.isCompact.isBounded.exists_norm_le
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:ℂ) (X+Y)) ?_
  intro z hz
  have h0 := mul_ne_zero_iff.mp (show χ z.im * B (z.re,h z) ≠ 0 from hz)
  have he := hY z.im (subset_tsupport _ h0.1)
  rw [Real.norm_eq_abs] at he
  rw [mem_closedBall,dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (le_of_not_gt (fun hn => h0.2 (hX _ hn))) he)

lemma vG_smooth (hB : ContDiff ℝ 1 B) (h0 : Flat B) (hh : OffH h)
    (hc : ContDiff ℝ 1 χ) : ContDiff ℝ 1 (vertical χ * atGraph h B) :=
  (hc.comp Complex.imCLM.contDiff).mul (smoothGraph hB h0 hh)

lemma vG_lip (hB : ContDiff ℝ 1 B) (h0 : Flat B) (hX : Horiz B) (hh : OffH h)
    (hc : ContDiff ℝ 1 χ) (hc' : HasCompactSupport χ) :
    ∃ K : ℝ≥0, LipschitzWith K (vertical χ * atGraph h B) :=
  compact_lip (vG_smooth hB h0 hh hc).locallyLipschitz (vG_compact hX hc' h)

end Weak
#print axioms Weak.ed_graph
#print axioms Weak.dxds
end Split509
