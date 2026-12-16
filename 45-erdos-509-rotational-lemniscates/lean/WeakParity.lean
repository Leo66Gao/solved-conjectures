import WeakDuality
import Mathlib.Analysis.Calculus.ContDiff.Convolution
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

abbrev Pt := ℝ × ℝ
def reflect (u : Pt) : Pt := (u.1,-u.2)

def Parity (B : Test) (a : ℝ) : Prop := ∀ u, B (reflect u) = a * B u
variable {B C : Test} {a b : ℝ}

lemma Parity.dx (hb : Parity B a) (hd : Differentiable ℝ B) : Parity (Split509.dx B) a := by
  rintro ⟨x,s⟩
  have he : (fun t => B (t,-s)) = fun t => a * B (t,s) :=
    funext fun t => hb (t,s)
  have hh := dx_eq hd x (-s)
  rw [he] at hh
  exact hh.unique ((dx_eq hd x s).const_mul a)

lemma Parity.ds (hb : Parity B a) (hd : Differentiable ℝ B) : Parity (Split509.ds B) (-a) := by
  rintro ⟨x,s⟩
  have he : (fun t => B (x,-t)) = fun t => a * B (x,t) :=
    funext fun t => hb (x,t)
  have hh : HasDerivAt (fun t => B (x,-t)) (Split509.ds B (x,-s) * -1) s :=
    (ds_eq hd x (-s)).comp s (hasDerivAt_id' s).neg
  rw [he] at hh
  have hu := hh.unique ((ds_eq hd x s).const_mul a)
  change Split509.ds B (x,-s) = -a * Split509.ds B (x,s)
  linarith

lemma Parity.zero (hb : Parity B (-1)) (x : ℝ) : B (x,0)=0 := by
  have h := hb (x,0)
  rw [reflect,neg_zero] at h
  linarith

lemma Parity.mul (hb : Parity B a) (hc : Parity C b) : Parity (B*C) (a*b) := by
  intro u
  rw [Pi.mul_apply,Pi.mul_apply,hb,hc]
  ring

lemma Parity.add (hb : Parity B a) (hc : Parity C a) : Parity (B+C) a := by
  intro u
  rw [Pi.add_apply,Pi.add_apply,hb,hc,mul_add]

lemma Parity.sub (hb : Parity B a) (hc : Parity C a) : Parity (B-C) a := by
  intro u
  rw [Pi.sub_apply,Pi.sub_apply,hb,hc,mul_sub]

lemma integral_reflect (B : Test) : (∫ u, B (reflect u)) = ∫ u, B u := by
  have h : MeasurePreserving reflect :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
  exact h.integral_comp ((MeasurableEquiv.refl ℝ).prodCongr
    (MeasurableEquiv.neg ℝ)).measurableEmbedding B

lemma even_real {f : ℝ → ℝ} (hf : Integrable f) (he : ∀ s, f (-s) = f s) :
    (∫ s, f s) = 2 * ∫ s in Ici 0, f s := by
  have h₀ : (∫ s in Ici 0, f s) = ∫ s in Iic 0, f s := by
    rw [← integral_indicator measurableSet_Ici,← integral_indicator measurableSet_Iic,
      ← integral_neg_eq_self ((Ici 0).indicator f) volume]
    simp [indicator,he]
  have hi := intervalIntegral.integral_Iic_add_Ioi (b := 0) hf.integrableOn hf.integrableOn
  rw [←h₀,← integral_Ici_eq_integral_Ioi] at hi
  linarith

lemma even_double (hf : Integrable B) (he : Parity B 1) :
    (∫ u, B u) = 2 * ∫ u, B u ∂upperVolume := by
  have hf' : Integrable B ((volume : Measure ℝ).prod volume) := hf
  have hu : Integrable B upperVolume := hf'.mono_measure
    (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [Measure.volume_eq_prod,integral_prod _ hf',integral_prod _ hu,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf'.prod_right_ae] with x hx
  exact even_real hx (fun s => by simpa [reflect] using he (x,s))

/-- The extension is even in the value coordinate. -/
def evenExt (B : Test) (u : Pt) : ℝ := B (u.1,|u.2|)

lemma parity_evenExt (B : Test) : Parity (evenExt B) 1 := by
  intro u
  simp [evenExt,reflect]

lemma weight_even {q : ℂ[X]} {r : ℝ} (hb : Balanced q r) (p : ℝ) : Continuous (evenExt (weight q r p)) :=
  (weight_cont hb p).comp (show Continuous (fun u : Pt => (u.1,|u.2|)) by fun_prop)

lemma upper_nonneg : ∀ᵐ u ∂upperVolume, 0 ≤ u.2 := by
  exact (Measure.ae_prod_iff_ae_ae (by measurability : MeasurableSet {u : Pt | 0 ≤ u.2})).mpr
    (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ici)

lemma upper_evenExt (B : Test) : evenExt B =ᵐ[upperVolume] B := by
  filter_upwards [upper_nonneg] with u hu
  simp [evenExt,abs_of_nonneg hu]

end Weak
#print axioms Weak.even_double
end Split509
