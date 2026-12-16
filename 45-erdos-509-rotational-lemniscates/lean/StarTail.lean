import Centered
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


lemma Balanced.base (h : Balanced q r) :
    ∃ B > 0, ∀ x t : ℝ, ‖profile q r x t - G x t‖ ≤ B*(1+t^2)⁻¹ := by
  obtain ⟨B,hB,hh⟩ := h.decay
  refine ⟨B,hB,?_⟩
  intro x t
  rw [Real.norm_eq_abs,←div_eq_mul_inv]
  exact (hh x t).trans (div_le_div_of_nonneg_left hB.le (by positivity) (by nlinarith))

lemma Balanced.integrable (h : Balanced q r) (x : ℝ) :
    Integrable (fun t => profile q r x t - G x t) := by
  obtain ⟨B,_,hh⟩ := h.base
  exact (integrable_inv_one_add_sq.const_mul B).mono'
    ((prof_cont h.radius q x).sub (G_cont x)).aestronglyMeasurable (Eventually.of_forall (hh x))

lemma Balanced.W_cont (h : Balanced q r) : Continuous (W (profile q r)) := by
  obtain ⟨B,_,hh⟩ := h.base
  apply continuous_of_dominated
    (F:=fun x t => profile q r x t - G x t)
    (fun x => ((prof_cont h.radius q x).sub (G_cont x)).aestronglyMeasurable)
    (fun x => Eventually.of_forall (hh x)) (integrable_inv_one_add_sq.const_mul B)
  filter_upwards with t
  exact ((profile_growth h.degree h.radius).cont.sub G_growth.cont).comp
    (continuous_id.prodMk continuous_const)

def tailB (B L t : ℝ) := 2*B/(1+L+t^2)

lemma tail_dom {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L) (t : ℝ) :
    ‖tailB B L t‖ ≤ 2*B*(1+t^2)⁻¹ := by
  rw [tailB,Real.norm_eq_abs,abs_of_pos (by positivity),←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

lemma tail_int {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L) :
    Integrable (tailB B L) :=
  (integrable_inv_one_add_sq.const_mul (2*B)).mono'
    (show Continuous (tailB B L) by unfold tailB;fun_prop (disch:=intro x;positivity)).aestronglyMeasurable
    (Eventually.of_forall (tail_dom hB hL))

lemma tail_small {B ε : ℝ} (hB : 0 < B) (he : 0 < ε) :
    ∃ L > (1:ℝ), (∫ t, tailB B L t) < ε := by
  have hh : Tendsto (fun n : ℕ => ∫ t, tailB B n t) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (F:=fun n => tailB B n)
      (f:=fun _ => 0) (fun t => 2*B*(1+t^2)⁻¹)
      (fun n => (tail_int hB (Nat.cast_nonneg n)).aestronglyMeasurable)
      (integrable_inv_one_add_sq.const_mul (2*B))
      (fun n => Eventually.of_forall (tail_dom hB (Nat.cast_nonneg n))) (by
        filter_upwards with t
        have h : Tendsto (fun n : ℕ => 1+(n:ℝ)+t^2) atTop atTop :=
          (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop h)
    simpa using this
  obtain ⟨n,h1,h2⟩ := ((hh.eventually (gt_mem_nhds he)).and (tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (1:ℝ)))).exists
  exact ⟨n,h2,h1⟩

lemma tail_major {B L x t : ℝ} (hB : 0 < B) (hL : 1 < L)
    (h : L ≤ |x| ∨ L ≤ |t|) :
    B/(1+x^2+t^2) ≤ tailB B L t := by
  have hh : L ≤ x^2+t^2 := by
    rcases h with hx|ht
    · nlinarith [sq_abs x,sq_nonneg t]
    · nlinarith [sq_abs t,sq_nonneg x]
  rw [tailB,div_le_div_iff₀ (by positivity) (by linarith [sq_nonneg t])]
  nlinarith [mul_le_mul_of_nonneg_right hh hB.le,mul_nonneg (sq_nonneg x) hB.le]

lemma Balanced.W_zero (h : Balanced q r) : Tendsto (W (profile q r)) (cobounded ℝ) (𝓝 0) := by
  obtain ⟨B,hB,hh⟩ := h.decay
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨L,hL,hS⟩ := tail_small hB he
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop L)] with x hx
  rw [Real.norm_eq_abs] at hx
  rw [dist_zero_right,W]
  refine (norm_integral_le_integral_norm _).trans_lt ((integral_mono
    (h.integrable x).norm (tail_int hB (by linarith : 0 ≤ L)) ?_).trans_lt hS)
  intro t
  exact (hh x t).trans (tail_major hB hL (Or.inl hx))

def clippedDiff (g : Field2) (x u t : ℝ) := max (g x t) u - max (G x t) u

lemma Balanced.clipped_int (h : Balanced q r) (x u : ℝ) : Integrable (clippedDiff (profile q r) x u) :=
  (h.integrable x).norm.mono'
    ((((prof_cont h.radius q x).max continuous_const).sub
      ((G_cont x).max continuous_const))).aestronglyMeasurable
    (Eventually.of_forall fun _ => abs_max_sub_max_le_abs _ _ _)

lemma Balanced.clip_star (h : Balanced q r) (x : ℝ) (hy : 0 ≤ y) :
    Wstar (profile q r) x y ≤ ∫ t, clippedDiff (profile q r) x (G x y) t := by
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-y) y).Nonempty from ⟨0,neg_nonpos.mpr hy,hy⟩) (sample_cont q x).continuousOn
  obtain ⟨T,_,he⟩ := sample_threshold (x:=x) h.degree hy (H:=sample q x t) (fun _ h => ht h)
  let E := {t | sample q x t ≤ T}
  let u := G x y
  have hc : IsCompact E := sample_compact h.degree x T
  have hi : Integrable (fun t => max (u-G x t) 0) := by
    have hg : Continuous (fun t => max (u-G x t) 0) :=
      (continuous_const.sub (G_cont x)).max continuous_const
    refine hg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-y) (b:=y)) ?_)
    intro t ht
    by_contra ht'
    have hh : y < |t| := lt_of_not_ge (fun he => ht' (abs_le.mp he))
    exact ht (max_eq_right (sub_nonpos.mpr (vertical_mono (by rw [abs_of_nonneg hy];exact hh.le) x)))
  have ht := payoff_le h.degree h.radius hc.measurableSet hc.isBounded he x u
  have heq : clippedDiff (profile q r) x u = fun t =>
      profile q r x t - G x t + max (u-profile q r x t) 0 - max (u-G x t) 0 := by
    funext t
    unfold clippedDiff
    grind
  rw [star_by_threshold h.degree h.radius he,starCost,integral_G_payoff x hy,heq]
  erw [integral_sub ((h.integrable x).add (profile_minint h.degree h.radius x u)) hi,
    integral_add (h.integrable x) (profile_minint h.degree h.radius x u)]
  unfold payoff at *
  unfold W
  unfold u E at ht
  unfold u
  linarith

theorem Balanced.star_tail (h : Balanced q r) {p : ℝ} (hp : 0 < W (profile q r) p) (a L : ℝ) :
    ∃ R : ℝ, 0 < R ∧ L ≤ R ∧
    ∀ x y, -R ≤ x → x ≤ R → 0 ≤ y → y ≤ R →
      (x = -R ∨ x = R ∨ y = R) → Wstar (profile q r) (a+x) y ≤ W (profile q r) p / 2 := by
  obtain ⟨B,hB,hh⟩ := h.decay
  obtain ⟨N,hN,hS⟩ := tail_small hB (half_pos hp)
  obtain ⟨H,hH⟩ := (isCompact_Icc (a:=(-N,-N)) (b:=(N,N))).exists_bound_of_continuousOn
    (profile_growth h.degree h.radius).cont.continuousOn
  let R := max L (max (|a|+N+1) (exp H + 2))
  have hl : L ≤ R := le_max_left _ _
  have hr : |a|+N+1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have he : exp H + 2 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR : 0 < R := by linarith [exp_pos H]
  refine ⟨R,hR,hl,?_⟩
  intro x y _ _ hy _ hd
  refine (h.clip_star (a+x) hy).trans ((integral_mono (h.clipped_int (a+x) (G (a+x) y))
    (tail_int hB (by linarith : 0 ≤ N)) ?_).trans hS.le)
  intro t
  by_cases ho : N ≤ |a+x| ∨ N ≤ |t|
  · exact (le_abs_self _).trans ((abs_max_sub_max_le_abs _ _ _).trans
      ((hh (a+x) t).trans (tail_major hB hN ho)))
  push Not at ho
  have heq : y = R := by
    rcases hd with hx|hx|hy'
    · linarith [(abs_lt.mp ho.1).1,le_abs_self a]
    · linarith [(abs_lt.mp ho.1).2,neg_le_abs a]
    · exact hy'
  subst y
  have hg : profile q r (a+x) t ≤ H := (le_abs_self _).trans (hH (a+x,t)
    ⟨⟨(abs_le.mp ho.1.le).1,(abs_le.mp ho.2.le).1⟩,(abs_le.mp ho.1.le).2,(abs_le.mp ho.2.le).2⟩)
  have hG : H ≤ G (a+x) R := by
    have hu := (Complex.abs_im_le_norm _).trans (radial_slit (xy (a+x) R))
    rw [xy_im,abs_of_pos hR] at hu
    apply exp_le_exp.mp
    unfold G
    linarith
  have hn : 0 < N := by linarith
  apply le_trans _ (show 0 ≤ tailB B N t by unfold tailB; positivity)
  rw [clippedDiff,max_eq_right (hg.trans hG)]
  exact sub_nonpos.mpr (le_max_right _ _)

#print axioms Balanced.W_zero
#print axioms Balanced.star_tail
end Split509
