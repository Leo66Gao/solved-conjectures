import SlitFlux
import Rearrangement
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

def sample (q : ℂ[X]) (x y : ℝ) := ‖q.eval (xy x y)‖
def baseProfile (q : ℂ[X]) (r R : ℝ) :=
  (q.natDegree : ℝ)⁻¹ * (log (max (r ^ q.natDegree) R) - log (r ^ q.natDegree))

lemma sample_cont (q : ℂ[X]) (x : ℝ) : Continuous (sample q x) :=
  (q.continuous.comp (xy_cont x)).norm

lemma sample_compact (hn : q.natDegree ≠ 0) (x H : ℝ) :
    IsCompact {t | sample q x t ≤ H} := by
  have hd := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)
  have hc := (q.isProperMap_eval hd).isCompact_preimage (isCompact_closedBall (0 : ℂ) H)
  obtain ⟨B,hB⟩ := hc.isBounded.exists_norm_le
  refine isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le (sample_cont q x) continuous_const,?_⟩
  apply (isCompact_Icc (a := -B) (b := B)).isBounded.subset
  intro t ht
  have he : ‖xy x t‖ ≤ B := hB _ (by rw [mem_preimage,mem_closedBall,dist_zero_right];exact ht)
  simpa [abs_le] using (Complex.abs_im_le_norm _).trans he

lemma sample_finite (hn : q.natDegree ≠ 0) (x H : ℝ) :
    {t | sample q x t = H}.Finite := by
  let f := pulled q (x:ℂ) Complex.I
  let g := f.map (starRingEnd ℂ)
  have hf : f.natDegree ≠ 0 := by rwa [show f.natDegree = q.natDegree from pulled_degree Complex.I_ne_zero]
  have hg : g.natDegree = f.natDegree := natDegree_map _
  have hfn : f ≠ 0 := by intro h;rw [h,natDegree_zero] at hf;exact hf rfl
  have hgn : g ≠ 0 := by intro h;rw [h,natDegree_zero] at hg;exact hf hg.symm
  have hne : f*g - C ((H:ℂ)^2) ≠ 0 := by
    intro h
    have hu := congrArg natDegree h
    rw [natDegree_sub_C,natDegree_mul hfn hgn,hg,natDegree_zero] at hu
    omega
  apply ((finite_setOfPred_isRoot hne).preimage Complex.ofReal_injective.injOn).subset
  intro t ht
  have he : g.eval (t:ℂ) = (starRingEnd ℂ) (f.eval (t:ℂ)) := by
    simpa [g] using (eval_map_apply (p:=f) (starRingEnd ℂ) (t:ℂ))
  have hs : f.eval (t:ℂ) = q.eval (xy x t) := by
    simp only [f,pulled,eval_comp,eval_add,eval_mul,eval_C,eval_X,xy];congr 1;ring
  change sample q x t = H at ht
  change (f*g - C ((H:ℂ)^2)).eval (t:ℂ) = 0
  rw [eval_sub,eval_mul,eval_C,he,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    hs,← show ‖q.eval (xy x t)‖ = H from ht,Complex.ofReal_pow,sub_self]

lemma sample_length (hn : q.natDegree ≠ 0) (x : ℝ) :
    Continuous (fun H => volume.real {t | sample q x t ≤ H}) := by
  let E := fun H => {t | sample q x t ≤ H}
  let f := fun H => (E H).indicator (fun _ => (1:ℝ))
  have hi (H : ℝ) : Integrable (f H) := (integrableOn_const
    (sample_compact hn x H).measure_ne_top).integrable_indicator (sample_compact hn x H).measurableSet
  have he : (fun H => volume.real {t | sample q x t ≤ H}) = (fun H => ∫ t, f H t) := by
    funext H
    unfold f E
    rw [integral_indicator (sample_compact hn x H).measurableSet,
      setIntegral_const,smul_eq_mul,mul_one]
  rw [he,continuous_iff_continuousAt]
  intro H
  refine continuousAt_of_dominated (Eventually.of_forall fun h => (hi h).aestronglyMeasurable) ?_
    (hi (H+1)) ?_
  · filter_upwards [gt_mem_nhds (lt_add_one H)] with h hh
    filter_upwards with t
    change h < H+1 at hh
    simp only [f,indicator,E,mem_ofPred_eq]
    split_ifs <;> norm_num
    all_goals linarith
  · have hm : ∀ᵐ t : ℝ, sample q x t ≠ H := by
      rw [ae_iff]
      simpa only [ne_eq,not_not] using (sample_finite hn x H).measure_zero volume
    filter_upwards [hm] with t ht
    rcases ht.lt_or_gt with h|h
    · refine (continuousAt_const (y := (1:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with T hT
      exact indicator_of_mem (show t ∈ E T from (show sample q x t < T from hT).le) _
    · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with T hT
      exact indicator_of_notMem (show t ∉ E T from not_le.mpr hT) _

theorem sample_threshold (hn : q.natDegree ≠ 0) (hy : 0 ≤ y)
    {H : ℝ} (h : ∀ t ∈ Icc (-y) y, sample q x t ≤ H) :
    ∃ T ∈ Icc (-1) H, volume.real {t | sample q x t ≤ T} = 2*y := by
  have hn' : 0 ≤ H := (norm_nonneg _).trans (h 0 ⟨neg_nonpos.mpr hy,hy⟩)
  have he : {t | sample q x t ≤ -1} = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr (fun _ ht => (not_lt.mpr (norm_nonneg _))
      (lt_of_le_of_lt ht (show (-1:ℝ) < 0 by norm_num)))
  have hb : 2*y ∈ Icc (volume.real {t | sample q x t ≤ -1}) (volume.real {t | sample q x t ≤ H}) := by
    have hu := measureReal_mono (μ:=volume) (show Icc (-y) y ⊆ {t | sample q x t ≤ H} from fun _ ht => h _ ht)
      (sample_compact hn x H).measure_ne_top
    rw [volume_real_Icc_of_le (by linarith)] at hu
    rw [he,measureReal_empty]
    exact ⟨by linarith, by linarith⟩
  exact intermediate_value_Icc (show (-1:ℝ) ≤ H by linarith) (sample_length hn x).continuousOn hb

lemma threshold_interval (hn : q.natDegree ≠ 0) (hy : 0 < y)
    {T : ℝ} (he : volume.real {t | sample q x t ≤ T} = 2*y) :
    ∃ a : ℝ, ∃ d : ℝ, 0 < d ∧ Icc (a-d) (a+d) ⊆ {t | sample q x t ≤ T} := by
  have hc : ∃ t, sample q x t < T := by
    by_contra! h
    have hsub : {t | sample q x t ≤ T} ⊆ {t | sample q x t = T} :=
      fun t ht => le_antisymm ht (h t)
    have hz := (sample_finite hn x T).subset hsub |>.measure_zero volume
    rw [Measure.real,hz,ENNReal.toReal_zero] at he
    linarith
  obtain ⟨a,ha⟩ := hc
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp
    ((sample_cont q x).continuousAt.preimage_mem_nhds (gt_mem_nhds ha))
  refine ⟨a,d/2, by positivity, ?_⟩
  intro t ht
  have ht' : t ∈ ball a d := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  exact (show sample q x t < T from h ht').le
#print axioms sample_threshold
#print axioms threshold_interval
end Split509
