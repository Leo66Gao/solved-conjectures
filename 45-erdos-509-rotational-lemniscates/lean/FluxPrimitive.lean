import WeakPrimitive
import FluxVertical

open Polynomial Real Set Metric Filter Topology MeasureTheory
open scoped NNReal
noncomputable section
namespace Split509.Weak
variable {B : Test}

private lemma prim_lip_aux {x : ℝ} {M : ℝ≥0}
    (hc : Continuous (fun t : ℝ => B (x,t))) (h : ∀ t, ‖B (x,t)‖ ≤ (M:ℝ)) :
    LipschitzWith M (fun s : ℝ => prim B (x,s)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq,Real.dist_eq,← Real.norm_eq_abs]
  simp only [prim]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t s), add_sub_cancel_left]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => h y

/-- All vertical primitives of continuous minorants share a Lipschitz bound. -/
theorem prim_lip (hB : Continuous B) (hk : HasCompactSupport B) :
    ∃ L : ℝ≥0, ∀ C : Test, Continuous C → (∀ z, ‖C z‖ ≤ ‖B z‖) →
      ∀ x : ℝ, LipschitzWith L (fun s : ℝ => prim C (x,s)) := by
  obtain ⟨M,hm,hM⟩ := compact_bound hk hB
  refine ⟨⟨M,hm⟩,fun C hc h x => prim_lip_aux (hc.comp (by fun_prop)) ?_⟩
  exact fun t => (h (x,t)).trans (hM (x,t))

/-- Uniform vertical L¹ bound using the fixed projection of the compact support. -/
theorem prim_bound (hB : Continuous B) (hk : HasCompactSupport B) :
    ∃ L : ℝ≥0, ∀ C : Test, (∀ z, ‖C z‖ ≤ ‖B z‖) → ∀ u, ‖prim C u‖ ≤ (L:ℝ) := by
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.exists_norm_le
  obtain ⟨M,hm,hM⟩ := compact_bound hk hB
  let d := (Icc (-R) R).indicator (fun _ : ℝ => M)
  have hi : Integrable d := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hn : 0 ≤ᵐ[volume] d := Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => hm) _
  refine ⟨⟨∫ t, d t, integral_nonneg_of_ae hn⟩,?_⟩
  intro C h u
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    ((integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi.integrableOn
      (Eventually.of_forall ?_)).trans (setIntegral_le_integral hi hn))
  intro t
  refine (h (u.1,t)).trans ?_
  by_cases ht : t ∈ Icc (-R) R
  · rw [show d t = M from indicator_of_mem ht _]
    exact hM _
  · have h0 : B (u.1,t) = 0 := by
      by_contra hb
      have hh := hR _ (subset_tsupport _ hb)
      rw [Prod.norm_def,Real.norm_eq_abs, Real.norm_eq_abs] at hh
      exact ht (abs_le.mp ((le_max_right _ _).trans hh))
    rw [show d t = 0 from indicator_of_notMem ht _,h0,norm_zero]

theorem prim_prim_lip (hB : Continuous B) (hk : HasCompactSupport B) :
    ∃ L : ℝ≥0, ∀ C : Test, Continuous C → (∀ z, ‖C z‖ ≤ ‖B z‖) →
      ∀ x : ℝ, LipschitzWith L (fun s : ℝ => prim (prim C) (x,s)) := by
  obtain ⟨M,hM⟩ := prim_bound hB hk
  obtain ⟨L,hL⟩ := prim_lip hB hk
  exact ⟨M,fun C hc h x =>
    prim_lip_aux (hL C hc h x).continuous (fun t => hM C h (x,t))⟩

/-- Absolute convergence on the whole plane, including uniform control for
approximants with a common horizontal support and vertical Lipschitz constant. -/
theorem diff_tendsto {q : ℂ[X]} {r : ℝ} (hb : Balanced q r) {B : Test} {F : ℕ → Test}
    (hF : ∀ n, Continuous (F n)) (hX : ∃ X : ℝ, ∀ n u, X < |u.1| → F n u = 0)
    {L : ℝ≥0} (hl : ∀ n x, LipschitzWith L (fun s : ℝ => F n (x,s)))
    (ht : ∀ u : ℝ × ℝ, 0 ≤ u.2 → Tendsto (fun n => F n u) atTop (𝓝 (B u))) :
    Tendsto (fun n => ∫ z, (atGraph (green q r) (F n) - atGraph slitGreen (F n)) z)
      atTop (𝓝 (∫ z, (atGraph (green q r) B - atGraph slitGreen B) z)) := by
  obtain ⟨X,hX⟩ := hX
  obtain ⟨A,_,ha⟩ := hb.base
  let d := (Icc (-X) X).indicator (fun _ : ℝ => (L:ℝ)*A)
  have hI : Integrable d :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hd := (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mpr (hI.mul_prod integrable_inv_one_add_sq)
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (diff_int hb (hF n) ⟨X,hX n⟩ (hl n)).aestronglyMeasurable) hd ?_ ?_
  · intro n
    filter_upwards with z
    simp only [Pi.sub_apply,atGraph,Function.comp_apply, Complex.measurableEquivRealProd_apply,d]
    by_cases hz : z.re ∈ Icc (-X) X
    · rw [indicator_of_mem hz, mul_assoc]
      have h := ha z.re z.im
      rw [profile,G,to_plane] at h
      exact ((hl n z.re).norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left h L.coe_nonneg)
    · have h : X < |z.re| := not_le.mp (fun h => hz (abs_le.mp h))
      rw [indicator_of_notMem hz, hX n (z.re,green q r z) h, hX n (z.re,slitGreen z) h,
        sub_self,norm_zero,zero_mul]
  · filter_upwards with z
    have h := prof_nn hb.degree hb.radius z.re z.im
    rw [profile,to_plane] at h
    exact (ht (z.re,green q r z) h).sub (ht (z.re,slitGreen z) (slit_nonneg z))

#print axioms prim_bound
#print axioms prim_lip
#print axioms prim_prim_lip
#print axioms diff_tendsto
end Split509.Weak
