import WeakRaw
import HBounds

open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

variable {k f g A L M : Test} {a b C δ : ℝ} {q : ℂ[X]} {r p : ℝ}

lemma smear_parity_mul (hk : Parity k b) (hf : Parity f a) : Parity (smear k f) (a*b) := by
  intro u
  rw [smear_eq,← integral_reflect (fun v => f v * k (reflect u - v)),smear_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  have he : reflect u - reflect v = reflect (u-v) := by
    ext <;> simp [reflect]
    ring
  rw [he,hk,hf]
  ring

lemma int_upper (hf : Integrable f) : Integrable f upperVolume :=
  hf.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)

lemma adj_term (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (he : ∀u,k (-u) = k u)
    (pk : Parity k a) (ha : a*a=1) (hf : Integrable f) (cf : HasCompactSupport f)
    (pf : Parity f a) (hg : Continuous g) (pg : Parity g 1) (hb : ∀ u,‖g u‖ ≤ C) :
    Integrable (fun u => g u * smear k f u) upperVolume ∧
    Integrable (fun u => f u * smear k g u) upperVolume ∧
    (∫u, g u * smear k f u ∂upperVolume) = ∫u, f u * smear k g u ∂upperVolume := by
  have hi : Integrable (g * smear k f) :=
    (hg.mul (smear_smooth hk hc hf.locallyIntegrable).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := g) (smear_compact hc cf))
  have hi' : Integrable (f * smear k g) := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport f)
    · exact hf.integrableOn.mul_continuousOn
        (smear_smooth hk hc hg.locallyIntegrable).continuous.continuousOn cf.isCompact
    intro u hu
    rw [Pi.mul_apply,image_eq_zero_of_notMem_tsupport hu,zero_mul]
  have h₁ := even_double hi (by simpa only [one_mul,ha] using pg.mul (smear_parity_mul pk pf))
  have h₂ := even_double hi' (by simpa only [one_mul,ha] using pf.mul (smear_parity_mul pk pg))
  have hh : (∫u,(g*smear k f) u) = ∫u,(f*smear k g) u := smear_adj hk.continuous hc he hf hg hb
  refine ⟨int_upper hi,int_upper hi',?_⟩
  rw [h₁,h₂] at hh
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hh

def Phi (q : ℂ[X]) (r p : ℝ) (k : Test) : Test := smear k (evenExt (weight q r p))

lemma Kernel.Phi_smooth (hk : Kernel k δ) (hb : Balanced q r) (p : ℝ) :
    ContDiff ℝ ∞ (Phi q r p k) :=
  smear_smooth hk.smooth hk.compact (weight_even hb p).locallyIntegrable

lemma Kernel.Phi_parity (hk : Kernel k δ) (q : ℂ[X]) (r p : ℝ) :
    Parity (Phi q r p k) 1 :=
  smear_parity hk.refl (parity_evenExt _)

lemma Kernel.Phi_nonpos (hk : Kernel k δ) (hb : Balanced q r)
    (hs : StarInput (profile q r) p) (u : Pt) : Phi q r p k u ≤ 0 :=
  integral_nonpos fun _ => mul_nonpos_of_nonpos_of_nonneg (hb.H_nonpos hs _ _) (hk.nonneg _)

lemma Kernel.Phi_bound (hk : Kernel k δ)
    (hc : ∀ x s, |H (profile q r) p x s| ≤ C) (u : Pt) : |Phi q r p k u| ≤ C := by
  rw [←Real.norm_eq_abs,Phi,smear_shift]
  exact hk.avg (fun _ _ => hc _ _)


lemma Raw.smooth (ht : Raw A L M) (hk : Kernel k δ) :
    TensorTest (smear k A) (smear k L) (smear k M) :=
  ⟨smear_smooth hk.smooth hk.compact ht.ia.locallyIntegrable,
    smear_smooth hk.smooth hk.compact ht.il.locallyIntegrable,
    smear_smooth hk.smooth hk.compact ht.im.locallyIntegrable,
    smear_compact hk.compact ht.ka,smear_compact hk.compact ht.kl,smear_compact hk.compact ht.km⟩

/-- Duality applied after mollification; derivatives have been transferred off
the possibly discontinuous compactly supported tensor onto the regularized weight. -/
theorem Raw.adjoint (ht : Raw A L M) (hb : Balanced q r) (p : ℝ) (hk : Kernel k δ) :
    (∫ z, pull (green q r) (smear k A) (smear k L) (smear k M) z) -
    (∫ z, pull slitGreen (smear k A) (smear k L) (smear k M) z) =
    ∫ u, A u * ds (ds (Phi q r p k)) u - L u * dx (ds (Phi q r p k)) u +
      M u * dx (dx (Phi q r p k)) u ∂upperVolume := by
  have hT := ht.smooth hk
  have ha := ((smear_parity hk.refl ht.pa).ds (hT.a.differentiable (by simp))).zero
  have hl := (smear_parity hk.refl ht.pl).zero
  have h0 := hT.duality hb p ha hl
  have h1 : (∫ u, weight q r p u * curl (smear k A) (smear k L) (smear k M) u ∂upperVolume) =
      ∫ u, evenExt (weight q r p) u * curl (smear k A) (smear k L) (smear k M) u ∂upperVolume :=
    integral_congr_ae (by filter_upwards [upper_evenExt (weight q r p)] with u h; rw [h])
  rw [h0,h1]
  obtain ⟨C,_,hC⟩ := hb.H_bound p
  have hc : ∀u, ‖evenExt (weight q r p) u‖ ≤ C := fun _ => hC _ _
  have hg := weight_even hb p
  have he := parity_evenExt (weight q r p)
  have hkx := dx_inf hk.smooth
  have hks := ds_inf hk.smooth
  have kx := hk.refl.dx (hk.smooth.differentiable (by simp))
  have ks := hk.refl.ds (hk.smooth.differentiable (by simp))
  have kss : Parity (ds (ds k)) 1 := by
    simpa only [neg_neg] using ks.ds (hks.differentiable (by simp))
  obtain ⟨ia,ja,ea⟩ := adj_term (ds_inf hks) (compact_ds (compact_ds hk.compact))
    (invert_even_twice hk.smooth hk.inv (0,1) (0,1)) kss (by norm_num) ht.ia ht.ka ht.pa hg he hc
  obtain ⟨il,jl,el⟩ := adj_term (dx_inf hks) (compact_dx (compact_ds hk.compact))
    (invert_even_twice hk.smooth hk.inv (0,1) (1,0)) (ks.dx (hks.differentiable (by simp)))
    (by norm_num) ht.il ht.kl ht.pl hg he hc
  obtain ⟨im,jm,em⟩ := adj_term (dx_inf hkx) (compact_dx (compact_dx hk.compact))
    (invert_even_twice hk.smooth hk.inv (1,0) (1,0)) (kx.dx (hkx.differentiable (by simp)))
    (by norm_num) ht.im ht.km ht.pm hg he hc
  rw [curl,← dxds (hT.l.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))]
  simp only [Phi,Pi.add_apply,Pi.sub_apply,mul_add,mul_sub,
    smear_s hk.smooth hk.compact ht.ia.locallyIntegrable,
    smear_s hks (compact_ds hk.compact) ht.ia.locallyIntegrable,
    smear_s hk.smooth hk.compact ht.il.locallyIntegrable,
    smear_x hks (compact_ds hk.compact) ht.il.locallyIntegrable,
    smear_x hk.smooth hk.compact ht.im.locallyIntegrable,
    smear_x hkx (compact_dx hk.compact) ht.im.locallyIntegrable,
    smear_s hk.smooth hk.compact hg.locallyIntegrable,
    smear_x hk.smooth hk.compact hg.locallyIntegrable,
    smear_s hks (compact_ds hk.compact) hg.locallyIntegrable,
    smear_x hks (compact_ds hk.compact) hg.locallyIntegrable,
    smear_x hkx (compact_dx hk.compact) hg.locallyIntegrable]
  rw [integral_add (ia.sub' il) im,integral_sub ia il,ea,el,em,
    integral_add (ja.sub' jl) jm,integral_sub ja jl]

end Weak
#print axioms Weak.Raw.adjoint
end Split509
