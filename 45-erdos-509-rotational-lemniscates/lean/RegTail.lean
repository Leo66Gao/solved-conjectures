import RegCrease
/-!
Tail bounds from a single analytic germ in the compressed coordinates
(v,w)=(x·exp(−2s),exp(−2s)). Both coordinates shrink uniformly over
the entire confocal upper region, even on its two boundary arcs.
-/
open Set Real Filter Topology MeasureTheory Metric
open scoped ContDiff
noncomputable section
namespace Split509.Chart
open Weak
variable {p x s : ℝ}

def compress (u : ℝ × ℝ) : ℝ × ℝ :=
  (u.1 * exp (-u.2)^2, exp (-u.2)^2)
def farR (u : ℝ × ℝ) := 1 + u.2 + 2*u.1/(1+u.2)
def farD (p : ℝ) (u : ℝ × ℝ) :=
  √(farR u ^ 2 - (p+2) * (2*u.1+(2-p)*u.2))
def farA (p : ℝ) (u : ℝ × ℝ) := (farR u + farD p u) / (p+2)
def germ (p : ℝ) (u : ℝ × ℝ) :=
  log (farA p u + √(farA p u ^ 2 - u.2))
def asym (p : ℝ) (u : ℝ × ℝ) := u.2 + germ p (compress u)

lemma farR_eq (x s : ℝ) :
    farR (compress (x,s)) = exp (-s) * focus x s := by
  dsimp only [compress,farR,focus]
  rw [cosh_eq,exp_neg]
  have he := exp_pos s
  field_simp

lemma farD_eq (p : ℝ) (hb : b x ≤ s) :
    farD p (compress (x,s)) = exp (-s) * distP p x s := by
  have he : 0 ≤ distP p x s := sqrt_nonneg _
  have hh : distP p x s ^ 2 = (x-p)^2 + htSq x s := by
    rw [← distP_norm hb,xy_dist,height_sq hb]
  rw [farD,farR_eq,show (exp (-s) * focus x s)^2 -
      (p+2) * (2*(compress (x,s)).1+(2-p)*(compress (x,s)).2) =
      (exp (-s)*distP p x s)^2 by
    rw [mul_pow,mul_pow,← focus_sq,hh]; unfold compress; dsimp;ring]
  exact Real.sqrt_sq (by positivity)

lemma farA_eq (p : ℝ) (hb : b x ≤ s) :
    farA p (compress (x,s)) = exp (-s) * axisP p x s := by
  rw [farA,farR_eq,farD_eq p hb,axisP];ring

lemma high_asym (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hs : 0 < s) :
    high p (x,s) = asym p (x,s) := by
  have h := axisP_large hp hp' hb (.inr hs.ne')
  have hk : axisP p x s + √(axisP p x s^2-1) ≠ 0 := by positivity
  have he : farA p (compress (x,s)) ^ 2 - (compress (x,s)).2 =
      exp (-s)^2 * (axisP p x s ^ 2 - 1) := by
    rw [farA_eq p hb]; dsimp [compress];ring
  rw [← F_high hp hp' hb,F_axis hb,asym,germ,he,farA_eq p hb,Real.sqrt_mul (by positivity),
    Real.sqrt_sq (exp_pos _).le,← mul_add,Real.log_mul (exp_pos _).ne' hk,log_exp,arcosh]
  simp

lemma germ_smooth (hp : -2 < p) : ContDiffAt ℝ ⊤ (germ p) 0 := by
  have h : 0 < p+2 := by linarith
  have hR : ContDiffAt ℝ ⊤ farR 0 := by
    unfold farR;fun_prop (disch := norm_num)
  have hD : ContDiffAt ℝ ⊤ (farD p) 0 := by
    unfold farD;fun_prop (disch := norm_num [farR])
  have hA : ContDiffAt ℝ ⊤ (farA p) 0 := (hR.add hD).div_const _
  have hp0 : 0 < farA p 0 := by norm_num [farA,farR,farD];positivity
  have hx : 0 < farA p 0 ^ 2 - (0 : ℝ × ℝ).2 := by simp;positivity
  exact ContDiffAt.log (hA.add (((hA.pow 2).sub contDiffAt_snd).sqrt hx.ne'))
    (add_pos_of_pos_of_nonneg hp0 (sqrt_nonneg _)).ne'

lemma compress_bound (hb : b x ≤ s) : ‖compress (x,s)‖ ≤ 2 * exp (-s) := by
  have hs : 0 ≤ s := (G_nonneg x 0).trans hb
  have he := exp_pos (-s)
  have ht := exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  rw [Prod.norm_def]
  dsimp only [compress,Real.norm_eq_abs]
  rw [abs_mul,abs_of_nonneg (sq_nonneg (exp (-s))),max_le_iff]
  constructor
  · have hh : |x| * exp (-s) ≤ 2 := by
      have hb' := mul_le_mul_of_nonneg_right (upper_abscissa hb) he.le
      rw [cosh_eq,show 2*((exp s + exp (-s))/2) * exp (-s) =
        exp s * exp (-s) + exp (-s) * exp (-s) by ring,← exp_add,add_neg_cancel,exp_zero] at hb'
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hh he.le]
  · nlinarith

lemma asym_smooth (h : ContDiffAt ℝ ⊤ (germ p) (compress (x,s))) :
    ContDiffAt ℝ ⊤ (asym p) (x,s) :=
  contDiffAt_snd.add (h.fun_comp (x,s) (f := compress) (by unfold compress;fun_prop))

lemma high_d_asym (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hs : 0 < s)
    (h : ContDiffAt ℝ ⊤ (germ p) (compress (x,s))) :
    fderiv ℝ (high p) (x,s) = fderiv ℝ (asym p) (x,s) := by
  have ha := high_smooth hp hp' hb (.inr hs.ne')
  have ht : Tendsto (fun t => (x,t)) (𝓝[>] s) (𝓝 (x,s)) :=
    (show ContinuousAt (fun t => (x,t)) s by fun_prop).continuousWithinAt
  refine tendsto_nhds_unique_of_eventuallyEq ((ha.continuousAt_fderiv (by simp)).tendsto.comp ht)
    (((asym_smooth h).continuousAt_fderiv (by simp)).tendsto.comp ht) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
  have he : high p =ᶠ[𝓝 (x,t)] asym p := by
    filter_upwards [(b_continuous.comp continuous_fst).continuousAt.eventually_lt
      continuousAt_snd (hb.trans_lt ht)] with u hu
    exact high_asym hp hp' hu.le ((G_nonneg u.1 0).trans_lt hu)
  exact he.fderiv_eq

lemma asym_dx (h : ContDiffAt ℝ ⊤ (germ p) (compress (x,s))) :
    dx (asym p) (x,s) = fderiv ℝ (germ p) (compress (x,s)) (exp (-s)^2,0) := by
  have ht : HasDerivAt (fun t => compress (t,s)) (exp (-s)^2,0) x := by
    simpa [compress] using
      (((hasDerivAt_id' x).mul_const (exp (-s)^2)).prodMk (hasDerivAt_const _ (exp (-s)^2)))
  have he := ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x ht).const_add s
  exact ((asym_smooth h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    x (l := asym p) ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ s)) |>.unique he

lemma asym_ds (h : ContDiffAt ℝ ⊤ (germ p) (compress (x,s))) :
    ds (asym p) (x,s) - 1 = fderiv ℝ (germ p) (compress (x,s)) ((-2:ℝ) • compress (x,s)) := by
  have ht : HasDerivAt (fun t => compress (x,t)) ((-2:ℝ) • compress (x,s)) s := by
    have hu := ((hasDerivAt_id' s).neg.exp).pow 2
    convert! (hu.const_mul x).prodMk hu using 1
    ext <;> simp [compress] <;> ring
  have he := (hasDerivAt_id' s).add ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s ht)
  rw [(ds_vertical ((asym_smooth h).differentiableAt (by simp))).unique he]
  ring

theorem high_tail (hp : -2 < p) (hp' : p < 2) :
    ∃ C > (0:ℝ), ∃ R : ℝ, ∀ {x s : ℝ}, R ≤ s → b x ≤ s →
      DifferentiableAt ℝ (high p) (x,s) ∧ |dx (high p) (x,s)| ≤ C * exp (-s)^2 ∧
        |ds (high p) (x,s)-1| ≤ C * exp (-s) := by
  let C := ‖fderiv ℝ (germ p) 0‖ + 1
  have hc : 0 < C := by unfold C; positivity
  have hs := germ_smooth hp
  have he : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ),
      ContDiffAt ℝ ⊤ (germ p) u ∧ ‖fderiv ℝ (germ p) u‖ < C :=
    (hs.eventually (by simp)).and ((hs.continuousAt_fderiv (by simp)).norm.eventually
      (gt_mem_nhds (show ‖fderiv ℝ (germ p) 0‖ < C by unfold C; linarith)))
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp he
  have ht : Tendsto (fun s => 2 * exp (-s)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul (2:ℝ)
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds hε)))
  refine ⟨4*C, by positivity, R, ?_⟩
  intro x s hs' hb
  obtain ⟨hs,hsm⟩ := hR s hs'
  have hu := compress_bound hb
  obtain ⟨hg,hd⟩ := h (y := compress (x,s)) (by rw [dist_zero_right];exact hu.trans_lt hsm)
  have heq := high_d_asym hp hp' hb hs hg
  refine ⟨(high_smooth hp hp' hb (.inr hs.ne')).differentiableAt (by simp),?_,?_⟩
  · rw [show dx (high p) (x,s) = dx (asym p) (x,s) by rw [dx,heq];rfl,
      asym_dx hg,← Real.norm_eq_abs]
    refine ((fderiv ℝ (germ p) (compress (x,s))).le_opNorm _).trans ?_
    rw [Prod.norm_def]
    simp only [Real.norm_eq_abs,abs_zero,abs_of_nonneg (sq_nonneg (exp (-s))),max_eq_left (sq_nonneg (exp (-s)))]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · rw [show ds (high p) (x,s) = ds (asym p) (x,s) by rw [ds,heq];rfl,
      asym_ds hg,← Real.norm_eq_abs]
    refine ((fderiv ℝ (germ p) (compress (x,s))).le_opNorm _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    norm_num
    exact (mul_le_mul hd.le (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
      (by positivity) hc.le).trans (by ring_nf;exact le_rfl)

#print axioms high_tail
end Split509.Chart
