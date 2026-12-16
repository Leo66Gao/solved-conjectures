import WeakGreen
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509

namespace Weak
variable {f g : ℂ → ℝ} {K : ℝ≥0} {z : ℂ}

lemma ed_smooth (e : ℂ) (hh : HarmonicAt g z) :
    ContDiffAt ℝ 1 (ed e g) z :=
  (hh.1.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const

lemma smooth_mul (hf : LocallyLipschitz f) (hg : ∀ z ∈ tsupport f, ContDiffAt ℝ 1 g z) :
    LocallyLipschitz (f * g) := by
  intro z
  by_cases hz : z ∈ tsupport f
  · have hc : ContinuousAt (fun x => (f x,g x)) z :=
      hf.continuous.continuousAt.prodMk_nhds (hg z hz).continuousAt
    obtain ⟨L,S,hS,hL⟩ := hf z
    obtain ⟨L',T,hT,hL'⟩ := (hg z hz).exists_lipschitzOnWith
    obtain ⟨M,U,hU,hM⟩ := (show ContDiffAt ℝ 1 (fun p : ℝ × ℝ => p.1*p.2) (f z,g z)
      from by fun_prop).exists_lipschitzOnWith
    refine ⟨M * max L L', (S ∩ T) ∩ (fun x => (f x,g x)) ⁻¹' U,
      inter_mem (inter_mem hS hT) (hc.preimage_mem_nhds hU),?_⟩
    exact hM.comp (((hL.mono inter_subset_left).prodMk (hL'.mono inter_subset_right)).mono
      inter_subset_left) (fun _ hx => hx.2)
  · refine ⟨0,{x | f x = 0},notMem_tsupport_iff_eventuallyEq.mp hz,
      LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    simp [show f x = 0 from hx, show f y = 0 from hy]

lemma ed_product (e : ℂ) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ed e (f * g) z = f z * ed e g z + g z * ed e f z := by
  simp only [ed,fderiv_mul hf hg,add_apply,smul_apply,smul_eq_mul]

lemma ed_twice (e : ℂ) (hh : HarmonicAt g z) :
    ed e (ed e g) z = fderiv ℝ (fderiv ℝ g) z e e := by
  have hh' := (hh.1.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  change fderiv ℝ (fun x => fderiv ℝ g x ((fun _ : ℂ => e) x)) z e = _
  rw [fderiv_clm_apply hh' (differentiableAt_const e)]
  simp

lemma ed_harm (hh : HarmonicAt g z) :
    ed 1 (ed 1 g) z + ed Complex.I (ed Complex.I g) z = 0 := by
  have he := hh.2.eq_of_nhds
  rw [laplacian_eq_iteratedFDeriv_complexPlane] at he
  rw [ed_twice _ hh,ed_twice _ hh]
  simpa [iteratedFDeriv_two_apply] using he

def pairD (f g : ℂ → ℝ) (z : ℂ) :=
  ed 1 f z * ed 1 g z + ed Complex.I f z * ed Complex.I g z

lemma product_div (e : ℂ) (hf : LocallyLipschitz f) (hs : HasCompactSupport f)
    (hh : ∀ z ∈ tsupport f, HarmonicAt g z) :
    Integrable (ed e (f * ed e g)) ∧ (∫ z, ed e (f * ed e g) z) = 0 := by
  have hl := smooth_mul hf (fun z hz => ed_smooth e (hh z hz))
  have hk : HasCompactSupport (f * ed e g) := hs.mul_right
  obtain ⟨_,hg⟩ := compact_lip hl hk
  exact ⟨ed_int e hg hk, ed_zero e hg hk⟩

/-- Weak harmonicity against compactly supported Lipschitz test functions, first
when the support is wholly inside the harmonic region. -/
theorem weak_interior (hf : LocallyLipschitz f) (hs : HasCompactSupport f)
    (hh : ∀ z ∈ tsupport f, HarmonicAt g z) :
    Integrable (pairD f g) ∧ (∫ z, pairD f g z) = 0 := by
  obtain ⟨_,hL⟩ := compact_lip hf hs
  obtain ⟨h₁,e₁⟩ := product_div 1 hf hs hh
  obtain ⟨h₂,e₂⟩ := product_div Complex.I hf hs hh
  have he : pairD f g =ᵐ[volume]
      (ed 1 (f * ed 1 g)) + (ed Complex.I (f * ed Complex.I g)) := by
    filter_upwards [hL.ae_differentiableAt (μ := volume)] with z hz
    by_cases h : z ∈ tsupport f
    · have h' := hh z h
      rw [Pi.add_apply,ed_product _ hz ((ed_smooth _ h').differentiableAt one_ne_zero),
        ed_product _ hz ((ed_smooth _ h').differentiableAt one_ne_zero),pairD]
      linear_combination -(f z) * (ed_harm h')
    · have hp (e : ℂ) : z ∉ tsupport (f * ed e g) := fun h' => h (tsupport_mul_subset_left h')
      simp only [Pi.add_apply,pairD,ed,fderiv_of_notMem_tsupport ℝ h,
        fderiv_of_notMem_tsupport ℝ (hp _),zero_apply,zero_mul,add_zero]
  refine ⟨(h₁.add h₂).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add' h₁ h₂,e₁,e₂,add_zero]

end Weak
#print axioms Weak.weak_interior
end Split509
