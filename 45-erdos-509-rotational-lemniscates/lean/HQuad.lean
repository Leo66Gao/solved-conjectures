import Quadratic
import WeakGreen
import Mathlib.Analysis.Convex.Deriv
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}


lemma G_vertical (x y : ℝ) : |y| ≤ 2*sinh (G x y) := by
  rw [←height_of_G x y]
  refine sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (sinh_nonneg_iff.mpr (G_nonneg x y)),?_⟩
  have hh : 0 < cosh (G x y) := cosh_pos _
  rw [tanh_eq_sinh_div_cosh,div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x*sinh (G x y))]

lemma H_lower (hb : Balanced q r) (x : ℝ) (hs : 0 ≤ s) :
    -(4*sinh s*s) - deficit (profile q r) p x ≤ H (profile q r) p x s := by
  let L := 2*sinh s
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (sinh_nonneg_iff.mpr hs)
  let E := Icc (-L) L
  have hc : IntegrableOn (fun _ => -s) E := integrableOn_const isCompact_Icc.measure_ne_top
  have he : MeasurableSet E := measurableSet_Icc
  have hi : Integrable (fun t => hinge (profile q r) G x t s) := by
    refine (hb.integrable x).norm.mono' ?_ (Eventually.of_forall fun _ => hinge_abs _ _ _ _)
    have h1 := prof_cont hb.radius q x
    have h2 := G_cont x
    have hc' : Continuous (fun t => hinge (profile q r) G x t s) := by unfold hinge; fun_prop
    exact hc'.aestronglyMeasurable
  have hh : (∫ t, E.indicator (fun _ => -s) t) = -(4*sinh s*s) := by
    rw [integral_indicator he,setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
    unfold L;ring
  rw [H,←hh]
  refine sub_le_sub ?_ le_rfl
  apply integral_mono (hc.integrable_indicator he) hi
  intro t
  change E.indicator (fun _ => -s) t ≤ hinge (profile q r) G x t s
  unfold hinge
  by_cases ht : t ∈ E
  · rw [indicator_of_mem ht]
    have := G_nonneg x t
    grind
  have h' : s ≤ G x t := by
    by_contra! h
    exact ht (abs_le.mp ((G_vertical x t).trans
      (mul_le_mul_of_nonneg_left (sinh_le_sinh.mpr h.le) (by norm_num))))
  rw [indicator_of_notMem ht,max_eq_right (sub_nonpos.mpr h'),sub_zero]
  exact le_max_right _ _

theorem Balanced.H_quad (hb : Balanced q r) (hs : StarInput (profile q r) p)
    (hp : -2 < p) (hp' : p < 2) :
    ∃ C>0, ∃ d>0, ∀ x s, |x-p| ≤ d → 0 ≤ s → s ≤ d →
      |H (profile q r) p x s| ≤ C*((x-p)^2+s^2) := by
  obtain ⟨B,hB,he⟩ := hb.quadratic hp hp' hs
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.eventually_iff.mp he
  obtain ⟨K,hK⟩ := contDiff_sinh.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  refine ⟨B+4*K,by positivity,min 1 δ,by positivity,?_⟩
  intro x s hx hs₀ hs'
  have hu := hd (x:=x) (by rw [Metric.mem_closedBall,Real.dist_eq];exact hx.trans (min_le_right _ _))
  have hs₁ := hs'.trans (min_le_left _ _)
  have hk := hK.norm_sub_le (show s ∈ Icc (0:ℝ) 1 from ⟨hs₀,hs₁⟩)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  rw [sinh_zero,sub_zero,sub_zero,norm_eq_abs,norm_eq_abs,abs_of_nonneg hs₀] at hk
  rw [abs_of_nonpos (hb.H_nonpos hs x s)]
  have hh := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hk) hs₀
  linarith [(le_abs_self _).trans hu.1,H_lower (p:=p) hb x hs₀,
    mul_nonneg K.coe_nonneg (sq_nonneg (x-p)),mul_nonneg hB.le (sq_nonneg s)]
#print axioms Balanced.H_quad
end Split509
