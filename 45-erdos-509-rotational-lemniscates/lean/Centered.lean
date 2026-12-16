import StarEnvelope
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


def centroid (q : ℂ[X]) : ℂ := q.roots.sum / q.natDegree

structure Balanced (q : ℂ[X]) (r : ℝ) : Prop where
  degree : q.natDegree ≠ 0
  radius : 0 < r
  leading : ‖q.leadingCoeff‖ = r ^ q.natDegree
  vanishing : q.nextCoeff = 0

lemma pulled_balanced (hm : q.Monic) (hn : q.natDegree ≠ 0) {w : ℂ}
    (hw : w ≠ 0) : Balanced (pulled q (centroid q) w) ‖w‖ where
  degree := by rwa [pulled_degree hw]
  radius := norm_pos_iff.mpr hw
  leading := by
    have h : (C w * X + C (centroid q)).natDegree ≠ 0 := by
      simp [natDegree_add_C,natDegree_C_mul hw]
    rw [pulled_degree hw,pulled,leadingCoeff_comp h,
      leadingCoeff_add_of_degree_lt' (degree_C_lt_degree_C_mul_X hw),leadingCoeff_C_mul_X,
      hm.leadingCoeff,one_mul,norm_pow]
  vanishing := by
    rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff]
    suffices (pulled q (centroid q) w).roots.sum = 0 by rw [this,mul_zero]
    rw [pulled,roots_comp_C_mul_X_add_C _ _ _ (isUnit_iff_ne_zero.mpr hw),
      Multiset.sum_map_mul_left,Multiset.sum_map_sub,Multiset.map_id']
    have h : (q.roots.map (fun _ => centroid q)).sum = q.roots.sum := by
      change (q.roots.map (Function.const ℂ (centroid q))).sum = _
      rw [Multiset.map_const,Multiset.sum_replicate,← (IsAlgClosed.splits q).natDegree_eq_card_roots,
        nsmul_eq_mul,centroid,mul_div_cancel₀ _ (by exact_mod_cast hn : (q.natDegree : ℂ) ≠ 0)]
    rw [h,sub_self,mul_zero]

lemma Balanced.order (h : Balanced q r) : (q.eraseLead * X^2).degree ≤ (X^q.natDegree : ℂ[X]).degree := by
  have hd := natDegree_eraseLead_le_of_nextCoeff_eq_zero h.vanishing
  by_cases hn : 2 ≤ q.natDegree
  · rw [degree_X_pow]
    apply degree_le_of_natDegree_le
    exact natDegree_mul_le.trans (by rw [natDegree_X_pow];omega)
  have he : q.natDegree = 1 := by have := h.degree;omega
  have hf := h.vanishing
  simp [nextCoeff,he] at hf
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp (show q.eraseLead.natDegree = 0 by omega)
  have h0 := congrArg (fun p : ℂ[X] => p.coeff 0) hc
  simp [eraseLead_coeff,he,hf] at h0
  rw [← hc,h0]
  simp

lemma relative_log {a b C t : ℝ} (hb : 0 < b) (hC : 0 < C) (ht : 2*C ≤ t^2)
    (h : |a-b| *t^2 ≤ C*b) :
    |log a - log b| *t^2 ≤ 2*C := by
  have he : |a-b| ≤ b/2 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < t^2)
    nlinarith
  have ha : b/2 ≤ a := by linarith [(abs_le.mp he).1]
  have ha' : 0 < a := by linarith
  rcases le_total b a with hba|hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hb hba))]
    refine (mul_le_mul_of_nonneg_right (log_tangent ha' hb) (sq_nonneg t)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hb]
    rw [abs_of_nonneg (sub_nonneg.mpr hba)] at h
    nlinarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (log_le_log ha' hab)),neg_sub]
    refine (mul_le_mul_of_nonneg_right (log_tangent hb ha') (sq_nonneg t)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ ha']
    rw [abs_of_nonpos (sub_nonpos.mpr hab),neg_sub] at h
    nlinarith

lemma Balanced.green_decay (h : Balanced q r) :
    ∃ B > 0, ∀ᶠ z : ℂ in cobounded ℂ, |green q r z - log ‖z‖| *‖z‖^2 ≤ B := by
  obtain ⟨C,hC,hb⟩ := (Polynomial.isBigO_cobounded_of_degree_le h.order).exists_pos
  have hd : 0 < (q.natDegree : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h.degree
  have hr := h.radius
  let D := C/(r^q.natDegree)
  have hD : 0 < D := by unfold D;positivity
  have ht := q.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h.degree))
    (tendsto_norm_cobounded_atTop (E := ℂ))
  refine ⟨(q.natDegree : ℝ)⁻¹*(2*D),by positivity,?_⟩
  filter_upwards [hb.bound,ht.eventually (eventually_ge_atTop (r^q.natDegree)),
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0),
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (2*D+1))] with z hz hv h0 hD0
  have hD' : 2*D ≤ ‖z‖^2 := by nlinarith
  have he : |‖q.eval z‖ - r^q.natDegree*‖z‖^q.natDegree| * ‖z‖^2 ≤
      D * (r^q.natDegree*‖z‖^q.natDegree) := by
    rw [← h.leading,← norm_pow,← norm_mul]
    refine (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (sq_nonneg _)).trans ?_
    have he := congrArg (eval z) (eraseLead_add_C_mul_X_pow q)
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at he
    rw [sub_eq_iff_eq_add.mpr he.symm]
    simp only [eval_mul,eval_pow,eval_X,norm_mul,norm_pow] at hz
    rw [norm_mul,h.leading,norm_pow,← mul_assoc,show D * r^q.natDegree = C from
      div_mul_cancel₀ _ (by positivity)]
    exact hz
  have hem := relative_log (by positivity) hD hD' he
  rw [log_mul (by positivity) (by positivity),log_pow ‖z‖] at hem
  rw [green,max_eq_right hv,
    show (q.natDegree : ℝ)⁻¹ * (log ‖q.eval z‖ - log (r^q.natDegree)) - log ‖z‖ =
      (q.natDegree : ℝ)⁻¹ * (log ‖q.eval z‖ - (log (r^q.natDegree) + (q.natDegree : ℝ)*log ‖z‖))
      by field_simp;ring,
    abs_mul,abs_of_pos (inv_pos.mpr hd),mul_assoc]
  exact mul_le_mul_of_nonneg_left hem (inv_pos.mpr hd).le

lemma slit_decay (z : ℂ) (hz : 3 ≤ ‖z‖) : |slitGreen z - log ‖z‖| * ‖z‖^2 ≤ 4 := by
  have hn : z ∉ slit := by
    intro hs
    have := radial_slit z
    rw [(slit_zero _).mpr hs,exp_zero] at this
    linarith
  obtain ⟨d,hd,hw⟩ := outside_branch hn
  let w := (z+d)/2
  have hw' : 1 < ‖w‖ := hw
  have hw0 := norm_pos_iff.mp (zero_lt_one.trans hw')
  have ht : w + w⁻¹ = z := by field_simp; unfold w; linear_combination hd/4
  have hv : z * w = w^2 + 1 := by rw [← ht,add_mul,inv_mul_cancel₀ hw0,sq]
  rw [slit_formula hw'.le hv,show (4:ℝ) = 2*2 by norm_num]
  apply relative_log (by linarith) (by norm_num) (by nlinarith)
  refine (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (sq_nonneg _)).trans ?_
  have hdw : ‖z‖ ≤ ‖w‖ + 1 := by
    rw [← ht]
    exact (norm_add_le _ _).trans (add_le_add_right
      (by rw [norm_inv];exact inv_le_one_of_one_le₀ hw'.le) _)
  rw [show w-z = -w⁻¹ by rw [←ht];ring,norm_neg,norm_inv,inv_mul_eq_div,
    div_le_iff₀ (by linarith : 0 < ‖w‖)]
  nlinarith

theorem Balanced.decay (h : Balanced q r) :
    ∃ B > 0, ∀ x t : ℝ, |profile q r x t - G x t| ≤ B/(1+x^2+t^2) := by
  obtain ⟨C,hC,hh⟩ := h.green_decay
  have hb : IsBounded {z : ℂ | ¬ |green q r z - log ‖z‖| * ‖z‖^2 ≤ C} := by
    rw [isBounded_def]
    exact hh.mono fun _ hz => not_not.mpr hz
  obtain ⟨R,hR⟩ := hb.exists_norm_le
  let f := fun z => (green q r z - slitGreen z)*(1+‖z‖^2)
  have hc : Continuous f := ((green_continuous q h.radius).sub slit_continuous).mul
    (continuous_const.add (continuous_norm.pow 2))
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:ℂ) (max R 3)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max D (2*(C+4)),lt_of_lt_of_le (by positivity) (le_max_right _ _),?_⟩
  intro x t
  let z := xy x t
  have he : ‖z‖^2 = x^2+t^2 := by simpa [z] using xy_dist x t 0
  rw [le_div_iff₀ (by positivity),add_assoc,← he]
  change |green q r z - slitGreen z| * (1+‖z‖^2) ≤ _
  rcases le_or_gt ‖z‖ (max R 3) with hz|hz
  · have hb := hD z (by rwa [mem_closedBall,dist_zero_right])
    unfold f at hb
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 1+‖z‖^2)] at hb
    exact hb.trans (le_max_left _ _)
  have hz1 := (le_max_left R 3).trans_lt hz
  have hz3 := (le_max_right R 3).trans_lt hz
  have h1 : |green q r z - log ‖z‖| * ‖z‖^2 ≤ C :=
    Classical.byContradiction fun hc => (not_le.mpr hz1) (hR z hc)
  have h2 := slit_decay z hz3.le
  have h3 := abs_sub_le (green q r z) (log ‖z‖) (slitGreen z)
  rw [abs_sub_comm (log ‖z‖)] at h3
  apply le_trans _ (le_max_right _ _)
  calc
    _ ≤ (|green q r z - log ‖z‖| + |slitGreen z - log ‖z‖|) * (2*‖z‖^2) :=
      mul_le_mul h3 (by nlinarith) (by positivity) (by positivity)
    _ ≤ _ := by linarith

#print axioms Split509.pulled_balanced
#print axioms Split509.Balanced.decay
end Split509
