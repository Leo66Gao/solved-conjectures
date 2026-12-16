import WeakGraph
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509


namespace Weak
variable {B P A : Test} {h : ℂ → ℝ} {χ : ℝ → ℝ}

lemma dx_smooth (hB : ContDiff ℝ 2 B) : ContDiff ℝ 1 (dx B) :=
  (hB.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

lemma ds_smooth (hB : ContDiff ℝ 2 B) : ContDiff ℝ 1 (ds B) :=
  (hB.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

lemma norm_ed (h : ℂ → ℝ) (z : ℂ) :
    ‖∇ h z‖ ^ 2 = ed 1 h z ^ 2 + ed Complex.I h z ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply,ed,ed,← inner_gradient_left,← inner_gradient_left]
  simp [-inner_gradient_left,pow_two]

lemma ed_vG (e : ℂ) (hB : ContDiff ℝ 1 B) (h0 : Flat B) (hh : OffH h)
    (hc : ContDiff ℝ 1 χ) (z : ℂ) :
    ed e (vertical χ * atGraph h B) z =
      vertical χ z * (atGraph h (dx B) z * e.re + atGraph h (ds B) z * ed e h z)
      + atGraph h B z * (vertical (deriv χ) z * e.im) := by
  have hc' : ContDiff ℝ 1 (vertical χ) := hc.comp Complex.imCLM.contDiff
  rw [ed_product _ (hc'.differentiable one_ne_zero z)
      ((smoothGraph hB h0 hh).differentiable one_ne_zero z),
    ed_graph _ hB h0 hh,ed_vertical _ hc]

lemma ed_vG_int (e : ℂ) (hB : ContDiff ℝ 1 B) (h0 : Flat B) (hX : Horiz B)
    (hh : OffH h) (hc : ContDiff ℝ 1 χ) (hc' : HasCompactSupport χ) :
    Integrable (ed e (vertical χ * atGraph h B)) ∧
    (∫ z, ed e (vertical χ * atGraph h B) z) = 0 := by
  obtain ⟨_,hL⟩ := vG_lip hB h0 hX hh hc hc'
  have hk := vG_compact hX hc' h
  exact ⟨ed_int e hL hk,ed_zero e hL hk⟩

lemma vG_weak (hB : ContDiff ℝ 1 B) (h0 : Flat B) (hX : Horiz B) (hh : OffH h)
    (hc : ContDiff ℝ 1 χ) (hc' : HasCompactSupport χ) :
    Integrable (pairD (vertical χ * atGraph h B) h) ∧
    (∫ z, pairD (vertical χ * atGraph h B) h z) = 0 := by
  refine weak_interior (vG_smooth hB h0 hh hc).locallyLipschitz (vG_compact hX hc' h) ?_
  intro z hz
  exact hh.harmonic z (fun he =>
    notMem_tsupport_iff_eventuallyEq.mpr (h0.evGraph hh he) (tsupport_mul_subset_right hz))

/-- The pullback of a quadratic energy tensor with coefficients A, P_s, B_ss;
for a trial u(x,h), these are u_x², 2 u_x u_s, u_s². -/
def kinetic (h : ℂ → ℝ) (A P B : Test) (z : ℂ) : ℝ :=
  atGraph h A z + atGraph h (ds P) z * ed 1 h z + atGraph h (ds (ds B)) z * ‖∇ h z‖ ^ 2

/-- Scalar potential after eliminating all derivatives of the Green function;
its second derivative in s is the tensor's double curl. -/
def effective (A P B : Test) : Test := A - dx P + dx (dx B)

def fluxTest (h : ℂ → ℝ) (A P B : Test) (χ : ℝ → ℝ) (z : ℂ) : ℝ :=
  χ z.im * (kinetic h A P B z - atGraph h (effective A P B) z) -
    deriv (deriv χ) z.im * atGraph h B z

lemma flux_formula (A : Test) (hB : ContDiff ℝ 2 B) (h0 : Flat B)
    (hP : ContDiff ℝ 1 P) (hP0 : Flat P) (hh : OffH h) (hc : ContDiff ℝ 2 χ) :
    fluxTest h A P B χ =
    pairD (vertical χ * atGraph h (ds B)) h -
    ed 1 (vertical χ * atGraph h (dx B)) -
    ed Complex.I (vertical (deriv χ) * atGraph h B) +
    ed 1 (vertical χ * atGraph h P) := by
  have h1 : ContDiff ℝ 1 χ := hc.of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (deriv χ) := hc.deriv'
  have h3 : ContDiff ℝ 1 B := hB.of_le (by norm_num)
  have h0x : Flat (dx B) := h0.d (1,0)
  have h0s : Flat (ds B) := h0.d (0,1)
  ext z
  simp only [Pi.add_apply, Pi.sub_apply,pairD]
  rw [ed_vG _ (ds_smooth hB) h0s hh h1,ed_vG _ (ds_smooth hB) h0s hh h1,
    ed_vG _ (dx_smooth hB) h0x hh h1,ed_vG _ h3 h0 hh h2,ed_vG _ hP hP0 hh h1,
    dxds hB,fluxTest,kinetic,norm_ed]
  simp only [atGraph,effective,Pi.add_apply,Pi.sub_apply,vertical,
    Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]
  ring

/-- The localized quadratic balance holds for each field separately, including
the slit with its non-Lipschitz tips. The only surviving boundary term is
χ''(y) B(x,h), with no estimate on the gradient of h needed at infinity. -/
theorem local_balance (A : Test) (hB : ContDiff ℝ 2 B) (h0 : Flat B) (hX : Horiz B)
    (hP : ContDiff ℝ 1 P) (hP0 : Flat P) (hPX : Horiz P) (hh : OffH h)
    (hc : ContDiff ℝ 2 χ) (hc' : HasCompactSupport χ) :
    Integrable (fluxTest h A P B χ) ∧ (∫ z, fluxTest h A P B χ z) = 0 := by
  have h1 : ContDiff ℝ 1 χ := hc.of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (deriv χ) := hc.deriv'
  have h3 : ContDiff ℝ 1 B := hB.of_le (by norm_num)
  obtain ⟨i₀,e₀⟩ := vG_weak (ds_smooth hB) (h0.d _) (hX.d _) hh h1 hc'
  obtain ⟨i₁,e₁⟩ := ed_vG_int 1 (dx_smooth hB) (h0.d _) (hX.d _) hh h1 hc'
  obtain ⟨i₂,e₂⟩ := ed_vG_int Complex.I h3 h0 hX hh h2 hc'.deriv
  obtain ⟨i₃,e₃⟩ := ed_vG_int 1 hP hP0 hPX hh h1 hc'
  rw [flux_formula A hB h0 hP hP0 hh hc]
  refine ⟨((i₀.sub i₁).sub i₂).add i₃,?_⟩
  rw [integral_add' ((i₀.sub i₁).sub i₂) i₃,integral_sub' (i₀.sub i₁) i₂,
    integral_sub' i₀ i₁,e₀,e₁,e₂,e₃]
  norm_num

end Weak
#print axioms Weak.local_balance
end Split509
