import Sections
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

def payoff (g : Field2) (x y u : ℝ) :=
  2*y*u - ∫ t, max (u-g x t) 0

def starCost (g : Field2) (x y : ℝ) := W g x + ∫ t in Icc (-y) y, G x t

lemma profile_sample (q : ℂ[X]) (r x t : ℝ) :
    profile q r x t = baseProfile q r (sample q x t) := rfl

lemma profile_mono (q : ℂ[X]) (hr : 0 < r) : Monotone (baseProfile q r) := by
  intro u v huv
  unfold baseProfile
  refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) (by positivity)
  exact log_le_log ((pow_pos hr q.natDegree).trans_le (le_max_left _ _)) (max_le_max le_rfl huv)

lemma profile_minint (hn : q.natDegree ≠ 0) (hr : 0 < r) (x u : ℝ) :
    Integrable (fun t => max (u - profile q r x t) 0) := by
  have hc : Continuous (fun t => max (u - profile q r x t) 0) :=
    (continuous_const.sub (prof_cont hr q x)).max continuous_const
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (compact_low hn hr x u) ?_)
  intro t ht
  change profile q r x t ≤ u
  by_contra! h
  exact ht (max_eq_right (sub_nonpos.mpr h.le))

lemma payoff_le (hn : q.natDegree ≠ 0) (hr : 0 < r) {E : Set ℝ}
    (hm : MeasurableSet E) (hb : IsBounded E) (hlen : volume.real E = 2*y) (x u : ℝ) :
    payoff (profile q r) x y u ≤ ∫ t in E, profile q r x t := by
  have hi := ((prof_cont hr q x).continuousOn.integrableOn_compact
    (μ:=volume) hb.isCompact_closure).mono_set subset_closure
  have hc : IntegrableOn (fun _ => u) E := integrableOn_const hb.measure_lt_top.ne
  have ht := profile_minint hn hr x u
  have h := (setIntegral_mono_on (hc.sub hi) ht.integrableOn hm
    (fun t _ => le_max_left (u-profile q r x t) 0)).trans
      (setIntegral_le_integral ht (Eventually.of_forall fun _ => le_max_right _ _))
  simp only [Pi.sub_apply] at h
  rw [integral_sub hc hi,setIntegral_const,hlen,smul_eq_mul] at h
  unfold payoff
  linarith

lemma payoff_eq (hn : q.natDegree ≠ 0) (hr : 0 < r) {T : ℝ}
    (he : volume.real {t | sample q x t ≤ T} = 2*y) :
    payoff (profile q r) x y (baseProfile q r T) =
      ∫ t in {t | sample q x t ≤ T}, profile q r x t := by
  let E := {t | sample q x t ≤ T}
  let u := baseProfile q r T
  have hc : IsCompact E := sample_compact hn x T
  have h : (∫ t, max (u-profile q r x t) 0) = ∫ t in E, u - profile q r x t := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s:=E) ?_).symm.trans ?_
    · intro t ht
      exact max_eq_right (sub_nonpos.mpr
        (profile_mono q hr (le_of_not_ge (show ¬ sample q x t ≤ T from ht))))
    · exact setIntegral_congr_fun hc.measurableSet
        (fun _ ht => max_eq_left (sub_nonneg.mpr (profile_mono q hr ht)))
  unfold payoff
  have hi : IntegrableOn (fun _ => u) E volume := integrableOn_const hc.measure_ne_top
  have hi' : IntegrableOn (profile q r x) E volume := (prof_cont hr q x).continuousOn.integrableOn_compact hc
  change volume.real E = _ at he
  rw [h,integral_sub hi hi',setIntegral_const,he,smul_eq_mul]
  unfold u E
  ring

lemma star_by_threshold (hn : q.natDegree ≠ 0) (hr : 0 < r) {T : ℝ}
    (he : volume.real {t | sample q x t ≤ T} = 2*y) :
    Wstar (profile q r) x y =
      starCost (profile q r) x y - ∫ t in {t | sample q x t ≤ T}, profile q r x t := by
  refine le_antisymm (csSup_le ?_ ?_) (star_trial hn hr (sample_compact hn x T) he x)
  · exact ⟨_,_,(sample_compact hn x T).measurableSet,(sample_compact hn x T).isBounded,he,rfl⟩
  · rintro _ ⟨E,hm,hb,hl,rfl⟩
    exact sub_le_sub le_rfl ((payoff_eq hn hr he).symm.le.trans (payoff_le hn hr hm hb hl x _))

lemma star_optimal (hn : q.natDegree ≠ 0) (hr : 0 < r) (x : ℝ) (hy : 0 < y) :
    ∃ (E : Set ℝ) (a d : ℝ), IsCompact E ∧ volume.real E = 2*y ∧
      0 < d ∧ Icc (a-d) (a+d) ⊆ E ∧
      Wstar (profile q r) x y = starCost (profile q r) x y - ∫ t in E, profile q r x t := by
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-y) y).Nonempty from ⟨0,neg_nonpos.mpr hy.le,hy.le⟩)
    (sample_cont q x).continuousOn
  obtain ⟨T,_,he⟩ := sample_threshold (x:=x) hn hy.le (H:=sample q x t) (fun _ h => ht h)
  obtain ⟨a,d,hd,hi⟩ := threshold_interval hn hy he
  exact ⟨_,a,d,sample_compact hn x T,he,hd,hi,star_by_threshold hn hr he⟩
#print axioms star_optimal
end Split509
