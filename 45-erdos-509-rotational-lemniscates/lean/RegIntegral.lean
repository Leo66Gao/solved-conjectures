import RegUpper
import Mathlib.Analysis.Calculus.ParametricIntegral
open Set Real Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace Split509
namespace Chart
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : E × ℝ → V} {K : Set ℝ} {x : E}

def part (f : E × ℝ → V) (z : E × ℝ) : E →L[ℝ] V :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E ℝ)

omit [FiniteDimensional ℝ E] [CompleteSpace V] in
lemma part_derivative {u : E} {t : ℝ} (hd : DifferentiableAt ℝ f (u,t)) :
    HasFDerivAt (fun v => f (v,t)) (part f (u,t)) u :=
  hd.hasFDerivAt.comp (f := fun v => (v,t)) u ((hasFDerivAt_id u).prodMk (hasFDerivAt_const _ _))

omit [CompleteSpace V] in
lemma tube_C1 (hK : IsCompact K) (h : ∀ t ∈ K, ContDiffAt ℝ 1 f (x,t)) :
    ∃ B : Set E, B ∈ 𝓝 x ∧ IsCompact B ∧ ∀ u ∈ B, ∀ t ∈ K, ContDiffAt ℝ 1 f (u,t) := by
  let S := {z | ContDiffAt ℝ 1 f z}
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ hz =>
    (show ContDiffAt ℝ 1 f _ from hz).eventually (by simp)
  have hc : {x} ×ˢ K ⊆ S := by
    rintro ⟨u,t⟩ ⟨(rfl : u = x),ht⟩
    exact h t ht
  obtain ⟨U,T,hU,_,hx,ht,hsub⟩ := generalized_tube_lemma isCompact_singleton hK ho hc
  obtain ⟨B,hB,hx',hbu⟩ := exists_compact_subset hU (hx (mem_singleton x))
  exact ⟨B,mem_interior_iff_mem_nhds.mp hx',hB,fun _ hu _ hu' => hsub ⟨hbu hu,ht hu'⟩⟩

omit [FiniteDimensional ℝ E] [CompleteSpace V] in
lemma part_smooth {z : E × ℝ} {n : ℕ∞ω} (h : ContDiffAt ℝ (n + 1) f z) :
    ContDiffAt ℝ n (part f) z :=
  (h.fderiv_right le_rfl).clm_comp contDiffAt_const

omit [CompleteSpace V] in
lemma smooth_tube_derivative (hK : IsCompact K) (h : ∀ t ∈ K, ContDiffAt ℝ 1 f (x,t)) :
    HasFDerivAt (fun u => ∫ t in K, f (u,t)) (∫ t in K, part f (x,t)) x := by
  obtain ⟨B,hB,hc,hv⟩ := tube_C1 hK h
  have hf (u : E) (hu : u ∈ B) : ContinuousOn (fun t => f (u,t)) K := by
    intro t ht
    exact ((hv u hu t ht).continuousAt.comp
      (f := fun t => (u,t)) (by fun_prop)).continuousWithinAt
  have hh (u : E) (hu : u ∈ B) (t : ℝ) (ht : t ∈ K) : ContinuousAt (part f) (u,t) :=
    (part_smooth (n := 0) (by simpa using hv u hu t ht)).continuousAt
  have hd : ContinuousOn (fun t => part f (x,t)) K := by
    intro t ht
    exact ((hh _ (mem_of_mem_nhds hB) t ht).comp
      (f := fun t => (x,t)) (by fun_prop)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hc.prod hK).exists_bound_of_continuousOn (f := part f)
    (fun z hz => (hh _ hz.1 _ hz.2).continuousWithinAt)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun u t => f (u,t))
    (F' := fun u t => part f (u,t)) (bound := fun _ => C) hB ?_
    ((hf x (mem_of_mem_nhds hB)).integrableOn_compact hK) (hd.aestronglyMeasurable hK.measurableSet)
    ?_ (integrableOn_const hK.measure_ne_top) ?_
  · filter_upwards [hB] with u hu
    exact (hf u hu).aestronglyMeasurable hK.measurableSet
  · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht u hu
    exact hC _ ⟨hu,ht⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht u hu
    exact part_derivative ((hv u hu t ht).differentiableAt one_ne_zero)

/-- On a compact vertical segment, derivatives of the parameter integral are
integrals of the derivatives. No uniformity hypothesis or analytic closure assumed. -/
theorem integral_smooth (hK : IsCompact K) (h : ∀ t ∈ K, ContDiffAt ℝ ∞ f (x,t)) :
    ContDiffAt ℝ ∞ (fun u => ∫ t in K, f (u,t)) x := by
  rw [contDiffAt_infty]
  intro n
  induction n generalizing V with
  | zero =>
    obtain ⟨B,hB,_,hv⟩ := tube_C1 hK (f := f) (x := x)
      (fun t ht => (h t ht).of_le (by simp))
    rw [Nat.cast_zero,contDiffAt_zero]
    refine ⟨B,hB,fun u hu => ?_⟩
    exact (smooth_tube_derivative hK (hv u hu)).continuousAt.continuousWithinAt
  | succ n ih =>
    obtain ⟨B,hB,_,hv⟩ := tube_C1 hK (f := f) (x := x)
      (fun t ht => (h t ht).of_le (by simp))
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun u => ∫ t in K, part f (u,t),⟨B,hB, fun u hu => smooth_tube_derivative hK (hv u hu)⟩,
      ih (f := part f) ?_⟩
    exact fun t ht => part_smooth (by simpa using h t ht)

end Chart
#print axioms Chart.integral_smooth
end Split509

