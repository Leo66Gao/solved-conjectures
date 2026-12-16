import WeakGraph
import RegLower
open Set Real Filter Topology MeasureTheory InnerProductSpace
open scoped ContDiff
noncomputable section
namespace Split509
namespace Chart
open Weak
variable {f : Test} {g h : ℂ → ℝ} {w : ℝ × ℝ} {z : ℂ}

lemma dx_smooth {n : ℕ∞ω} (hf : ContDiffAt ℝ (n + 1) f w) :
    ContDiffAt ℝ n (dx f) w :=
  (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma ds_smooth {n : ℕ∞ω} (hf : ContDiffAt ℝ (n + 1) f w) :
    ContDiffAt ℝ n (ds f) w :=
  (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma mixed (hf : ContDiffAt ℝ 2 f w) : dx (ds f) w = ds (dx f) w := by
  have hd := (hf.fderiv_right (by norm_num : (1:ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have ht (a b : ℝ × ℝ) :
      fderiv ℝ (fun t => fderiv ℝ f t a) w b = fderiv ℝ (fderiv ℝ f) w b a := by
    change fderiv ℝ (fun t => fderiv ℝ f t ((fun _ : ℝ × ℝ => a) t)) w b = _
    rw [fderiv_clm_apply hd (differentiableAt_const a)]
    simp
  unfold dx ds
  rw [ht,ht]
  exact (hf.isSymmSndFDerivAt (by simp)) _ _

lemma ed_eq (e : ℂ) (he : g =ᶠ[𝓝 z] h) : ed e g =ᶠ[𝓝 z] ed e h := by
  filter_upwards [he.fderiv (𝕜 := ℝ)] with u hu
  unfold ed; rw [hu]

lemma ed2_eq (e : ℂ) (he : g =ᶠ[𝓝 z] h) : ed e (ed e g) z = ed e (ed e h) z :=
  (ed_eq e (ed_eq e he)).eq_of_nhds

lemma graph_dd (e : ℂ) (hf : ContDiffAt ℝ 2 f (z.re, g z)) (hg : HarmonicAt g z) :
    ed e (ed e (atGraph g f)) z =
      dx (dx f) (z.re,g z) * e.re^2 + 2 * dx (ds f) (z.re,g z) * e.re * ed e g z +
        ds (ds f) (z.re,g z) * (ed e g z)^2 + ds f (z.re,g z) * ed e (ed e g) z := by
  have ht : DifferentiableAt ℝ (fun u : ℂ => (u.re,g u)) z :=
    Complex.reCLM.differentiableAt.prodMk (hg.1.differentiableAt (by norm_num))
  have he : ed e (atGraph g f) =ᶠ[𝓝 z] fun u =>
      atGraph g (dx f) u * e.re + atGraph g (ds f) u * ed e g u := by
    filter_upwards [ht.continuousAt.eventually (hf.eventually (by norm_num)),hg.eventually]
      with u hu hv
    exact ed_graph_diff e (hu.differentiableAt (by norm_num)) (hv.1.differentiableAt (by norm_num))
  have hx := (dx_smooth (n := 1) (hf.of_le (by norm_num))).differentiableAt one_ne_zero
  have hs := (ds_smooth (n := 1) (hf.of_le (by norm_num))).differentiableAt one_ne_zero
  have h₁ : DifferentiableAt ℝ (atGraph g (dx f)) z := hx.comp z ht
  have h₂ : DifferentiableAt ℝ (atGraph g (ds f)) z := hs.comp z ht
  have h₃ := (ed_smooth e hg).differentiableAt one_ne_zero
  rw [(ed_eq e he).eq_of_nhds]
  rw [ed]
  rw [fderiv_fun_add (h₁.mul_const _) (h₂.fun_mul h₃),fderiv_mul_const h₁, fderiv_fun_mul h₂ h₃]
  simp only [add_apply,smul_apply,smul_eq_mul]
  have h₄ := ed_graph_diff e hx (hg.1.differentiableAt (by norm_num))
  have h₅ := ed_graph_diff e hs (hg.1.differentiableAt (by norm_num))
  rw [← mixed hf] at h₄
  simp only [ed] at h₄ h₅ ⊢
  rw [h₄,h₅]
  unfold atGraph
  ring

def conformal (c : ℝ) (a : ℂ) (z : ℂ) := c • (z-a)

lemma conformal_F (c : ℝ) (a z : ℂ) :
    HasFDerivAt (conformal c a) (c • ContinuousLinearMap.id ℝ ℂ) z :=
  ((hasFDerivAt_id z).sub_const a).const_smul c

lemma conformal_ed {c : ℝ} {a : ℂ} (e : ℂ)
    (hh : DifferentiableAt ℝ g (conformal c a z)) :
    ed e (g ∘ conformal c a) z = c * ed e g (conformal c a z) := by
  rw [ed,(hh.hasFDerivAt.comp z (conformal_F c a z)).fderiv]
  change fderiv ℝ g _ (c • e) = _
  rw [map_smul]; rfl

lemma conformal_ed2 {c : ℝ} {a : ℂ} (e : ℂ)
    (hh : HarmonicAt g (conformal c a z)) :
    ed e (ed e (g ∘ conformal c a)) z = c * (c * ed e (ed e g) (conformal c a z)) := by
  have he : ed e (g ∘ conformal c a) =ᶠ[𝓝 z] fun u => c * (ed e g ∘ conformal c a) u := by
    filter_upwards [(conformal_F c a z).continuousAt.eventually hh.eventually] with u hu
    exact conformal_ed e (hu.1.differentiableAt (by norm_num))
  have hd := (ed_smooth e hh).differentiableAt one_ne_zero
  have h' := hd.comp z (conformal_F c a z).differentiableAt
  rw [(ed_eq e he).eq_of_nhds,ed,fderiv_const_mul h',← conformal_ed e hd];rfl

lemma conformal_harm {c : ℝ} {a : ℂ} (hh : HarmonicAt g (conformal c a z)) :
    ed 1 (ed 1 (g ∘ conformal c a)) z +
      ed Complex.I (ed Complex.I (g ∘ conformal c a)) z = 0 := by
  rw [conformal_ed2 1 hh, conformal_ed2 Complex.I hh, ← mul_add,← mul_add,ed_harm hh, mul_zero,
    mul_zero]

variable {p x s : ℝ}

lemma U_atGraph (hp : -2 < p) :
    atGraph slitGreen (Function.uncurry (F p)) =
      slitGreen ∘ conformal ((ratio p)⁻¹) (midpoint p) := by
  ext u
  have h := transplant_slit p u.re u.im
  rw [G,to_plane,U_is_slit hp,to_plane] at h
  unfold atGraph Function.uncurry
  rw [h,Function.comp_apply,conformal,Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul]

lemma conformal_slit (hp : -2 < p) (hp' : p < 2) (hz : z ∉ slit) :
    conformal ((ratio p)⁻¹) (midpoint p) z ∉ slit := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  intro ht
  apply hz
  simp only [slit,conformal, Complex.smul_re,Complex.smul_im, Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im,sub_zero,smul_eq_mul,mem_ofPred_eq,abs_le] at ht ⊢
  obtain ⟨hy,h1,h2⟩ := ht
  rw [inv_mul_eq_div, le_div_iff₀ ha] at h1
  rw [inv_mul_eq_div, div_le_iff₀ ha] at h2
  exact ⟨(mul_eq_zero.mp hy).resolve_left (inv_ne_zero ha.ne'), by
    unfold midpoint ratio at h1 h2
    constructor <;> linarith⟩

lemma upper_graph (hp : -2 < p) (hp' : p < 2) (hz : z ∉ slit)
    (hf : ContDiffAt ℝ 2 f (z.re,slitGreen z))
    (he : atGraph slitGreen f =ᶠ[𝓝 z] atGraph slitGreen (Function.uncurry (F p))) :
    dx (dx f) (z.re,slitGreen z) + 2 * ed 1 slitGreen z * dx (ds f) (z.re,slitGreen z) +
      (ed 1 slitGreen z ^ 2 + ed Complex.I slitGreen z ^ 2) * ds (ds f) (z.re,slitGreen z) = 0 := by
  rw [U_atGraph hp] at he
  have hh := slit_harmonic hz
  have hu := conformal_harm (slit_harmonic (conformal_slit hp hp' hz))
  rw [← ed2_eq 1 he, ← ed2_eq Complex.I he, graph_dd 1 hf hh,
    graph_dd Complex.I hf hh,Complex.one_re,Complex.I_re] at hu
  linear_combination hu - ds f (z.re,slitGreen z) * ed_harm hh

lemma upper_PDE (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hs : 0 < s)
    (hf : ContDiffAt ℝ 2 f (x,s))
    (he : ∀ᶠ u : ℝ × ℝ in 𝓝 (x,s), b u.1 ≤ u.2 → F p u.1 u.2 = f u) :
    let z := xy x (height x s)
    dx (dx f) (x,s) + 2 * ed 1 slitGreen z * dx (ds f) (x,s) +
      (ed 1 slitGreen z ^ 2 + ed Complex.I slitGreen z ^ 2) * ds (ds f) (x,s) = 0 := by
  let z := xy x (height x s)
  have heq : (z.re,slitGreen z) = (x,s) := Prod.ext (xy_re _ _) (G_height hb)
  have hz : z ∉ slit := fun hn => hs.ne ((slit_zero z).mpr hn |>.symm.trans (G_height hb))
  have hg : atGraph slitGreen f =ᶠ[𝓝 z] atGraph slitGreen (Function.uncurry (F p)) := by
    have hc : Tendsto (fun u : ℂ => (u.re,slitGreen u)) (𝓝 z) (𝓝 (x,s)) :=
      heq ▸ (Complex.continuous_re.prodMk slit_continuous).tendsto z
    filter_upwards [hc.eventually he] with u hu
    have h : b u.re ≤ slitGreen u := by
      have h' := vertical_mono (show |(0:ℝ)| ≤ |u.im| by simp) u.re
      unfold G at h'
      rw [to_plane] at h'
      exact h'
    exact (hu h).symm
  have hf' : ContDiffAt ℝ 2 f (z.re,slitGreen z) := heq ▸ hf
  simpa only [heq] using upper_graph hp hp' hz hf' hg

def density (f : Test) (u : ℝ × ℝ) :=
  2 * ((dx (ds f) u)^2 - ds (ds f) u * dx (dx f) u)

lemma upper_nonneg (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hs : 0 < s)
    (hf : ContDiffAt ℝ 2 f (x,s))
    (he : ∀ᶠ u : ℝ × ℝ in 𝓝 (x,s), b u.1 ≤ u.2 → F p u.1 u.2 = f u) :
    0 ≤ density f (x,s) :=
  (upper_density _ _ _ _ _ (upper_PDE hp hp' hb hs hf he)).2

end Chart

theorem F_upper_nonneg {p x s : ℝ} (hp : -2 < p) (hp' : p < 2) (hb : b x < s) :
    0 ≤ Chart.density (Function.uncurry (F p)) (x,s) := by
  have hs : 0 < s := lt_of_le_of_lt (G_nonneg x 0) hb
  obtain ⟨f,hf,he⟩ := F_upper_extension hp hp' hb.le (Or.inr hs.ne')
  have heq : Function.uncurry (F p) =ᶠ[𝓝 (x,s)] f := by
    filter_upwards [he, ((b_continuous.comp continuous_fst).continuousAt.eventually_lt continuousAt_snd hb)] with u hu hv
    exact hu hv.le
  exact Chart.upper_nonneg hp hp' hb.le hs ((hf.of_le le_top).congr_of_eventuallyEq heq)
    (Eventually.of_forall fun _ _ => rfl)

#print axioms Chart.upper_PDE
#print axioms F_upper_nonneg
end Split509
