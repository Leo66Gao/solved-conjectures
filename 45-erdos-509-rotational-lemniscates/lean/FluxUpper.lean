import FluxLower
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}


lemma high_scalar {C M D R u v x y a t : ℝ} (hR : 1 ≤ R) (hD : 0 < D) (hM : 0 < M)
    (hu : |u-v| * R^2 ≤ C) (hv : |v| * R ≤ 1) (hx : |x| ≤ M * t^2)
    (hy : |y-1| ≤ M * t) (ha : |a| ≤ 1) (ht : 0 < t) (ht' : t * R ≤ D) :
    |x*a+y*u-v| * R^2 ≤ M * D^2 + M * D * (C+1) + C := by
  have hr := zero_le_one.trans hR
  have h1 := (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg x) ha).trans hx)
    (sq_nonneg R))
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ht.le hr) ht' 2) hM.le
  have h3 := mul_le_mul_of_nonneg_right hy hr
  have h4 := mul_le_mul_of_nonneg_left ht' hM.le
  have h5 := mul_le_mul (show |y-1| * R ≤ M*D by linarith) (derivative_size hR hv hu)
    (mul_nonneg (abs_nonneg _) hr) (mul_nonneg hM.le hD.le)
  rw [show x*a+y*u-v = x*a+(y-1)*u+(u-v) by ring]
  refine le_trans (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add_left (abs_add_le _ _) _)) (sq_nonneg _)) ?_
  rw [abs_mul, abs_mul]
  linarith

lemma upper_decay (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2) :
    ∃ K > (0:ℝ), ∀ᶠ z : ℂ in cobounded ℂ, b z.re < green q r z →
    ∀ e : ℂ, ‖e‖ ≤ 1 → |ed e (trialC q r p) z - ed e logN z| * ‖z‖^2 ≤ K := by
  obtain ⟨B,hB,hbnd⟩ := hb.green_decay
  obtain ⟨C,hC,hc⟩ := hb.green_grad
  obtain ⟨M,hM,T,hm⟩ := Chart.high_tail hp hp'
  refine ⟨M * exp B ^ 2 + M * exp B * (C+1) + C, by positivity,?_⟩
  filter_upwards [hbnd,hc,(tail_green hb).eventually (eventually_ge_atTop T),
    (tail_green hb).eventually (eventually_gt_atTop 0),
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with z h1 h2 hg hg' hR
  intro hl e hle
  obtain ⟨hd,hx,hs⟩ := hm hg hl.le
  have hev : ∀ᶠ w : ℂ in 𝓝 z, b w.re < green q r w :=
    (b_continuous.comp Complex.continuous_re).continuousAt.eventually_lt
      (green_continuous q hb.radius).continuousAt hl
  have heq : trialC q r p =ᶠ[𝓝 z] atGraph (green q r) (Chart.high p) := by
    filter_upwards [hev] with w hw
    exact Chart.F_high hp hp' hw.le
  have hdir : ed e (trialC q r p) z = ed e (atGraph (green q r) (Chart.high p)) z :=
    congrArg (fun L : ℂ →L[ℝ] ℝ => L e) heq.fderiv_eq
  have hdg := ((green_off hb.radius).harmonic z hg'.ne').1.differentiableAt (by norm_num)
  rw [hdir, ed_graph_diff e hd hdg]
  have hpos := zero_lt_one.trans_le hR
  refine high_scalar hR (exp_pos _) hM (dir_bound h2 hle) (dir_log_bd hpos hle) hx hs
    ((Complex.abs_re_le_norm _).trans hle) (exp_pos _) ?_
  have h := (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR (n:=2))).trans h1
  have hl' : -green q r z + log ‖z‖ ≤ B := by linarith [(abs_le.mp h).1]
  simpa only [exp_add,exp_log hpos] using exp_le_exp.mpr hl'

lemma trial_decay (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2) :
    ∃ K > (0:ℝ), ∀ᶠ z : ℂ in cobounded ℂ, green q r z ≠ b z.re →
    ∀ e : ℂ, ‖e‖ ≤ 1 → |ed e (trialC q r p) z - ed e logN z| * ‖z‖^2 ≤ K := by
  obtain ⟨K,hK,hk⟩ := upper_decay hb hp hp'
  obtain ⟨L,_,hl⟩ := lower_decay hb hp
  refine ⟨max K L,hK.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hk,hl] with z h1 h2
  intro hz e he
  rcases hz.lt_or_gt with h|h
  · exact (h2 h e he).trans (le_max_right _ _)
  · exact (h1 h e he).trans (le_max_left _ _)

lemma square_scalar {C D R u v a : ℝ} (hR : 1 ≤ R) (ha : |a| * R ≤ 1)
    (hu : |u-a| * R^2 ≤ C) (hv : |v-a| * R^2 ≤ D) :
    |u^2-v^2| * R^3 ≤ (C+D) * (C+D+2) := by
  have hr := zero_le_one.trans hR
  have hh : |u+v| * R ≤ C+D+2 := by
    linarith [mul_le_mul_of_nonneg_right (abs_add_le u v) hr, derivative_size hR ha hu,
      derivative_size hR ha hv]
  have hd := deriv_shift hu hv
  have h := mul_le_mul hd hh (by positivity) (le_trans (by positivity) hd)
  rw [show u^2-v^2 = (u-v)*(u+v) by ring, abs_mul]
  linarith

theorem energy_decay (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2) :
    ∃ C > (0:ℝ), ∀ᶠ z : ℂ in cobounded ℂ, green q r z ≠ b z.re →
    |‖∇ (trialC q r p) z‖ ^ 2 - ‖∇ (refC p) z‖ ^ 2| * ‖z‖ ^ 3 ≤ C := by
  obtain ⟨K,hK,hk⟩ := trial_decay hb hp hp'
  obtain ⟨L,hL,hl⟩ := ref_decay hp
  refine ⟨2 * ((K+L) * (K+L+2)), by positivity,?_⟩
  filter_upwards [hk,hl,tendsto_norm_cobounded_atTop.eventually
    (eventually_ge_atTop 1)] with z h1 h2 hR
  intro hz
  have h (e : ℂ) (he : ‖e‖ ≤ 1) :=
    square_scalar hR (dir_log_bd (zero_lt_one.trans_le hR) he) (h1 hz e he)
      (dir_bound h2.2.2 he)
  rw [norm_ed, norm_ed, add_sub_add_comm]
  exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans (by
    rw [add_mul,two_mul]; exact add_le_add (h 1 (by simp)) (h Complex.I (by simp)))

#print axioms energy_decay

lemma integrable_inf {C R a : ℝ} (hR : 1 ≤ R) (ha : |a| * R^3 ≤ C) :
    |a| ≤ 8*C * (1+R^2)^(-(3:ℝ)/2) := by
  have hr := zero_lt_one.trans_le hR
  have hh : (1+R^2)^((3:ℝ)/2) ≤ (2*R)^3 := by
    refine le_trans (rpow_le_rpow (by positivity) (show 1+R^2 ≤ (2*R)^2 by nlinarith)
      (by norm_num : (0:ℝ) ≤ 3/2)) ?_
    rw [← Real.rpow_natCast_mul (by positivity), show (↑(2:ℕ):ℝ)*(3/2) = 3 by norm_num,
      show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans (by linarith)

end Flux
open Flux
variable {q : ℂ[X]} {r p : ℝ}

/-- At infinity the O(1/r) common radial derivative cancels, leaving an
absolutely integrable O(1/r³) difference of squared gradient norms. -/
theorem Balanced.energy_diff_int (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) :
    Integrable (fun z : ℂ => ‖∇ (trialC q r p) z‖ ^ 2 - ‖∇ (refC p) z‖ ^ 2) := by
  obtain ⟨C,_,h⟩ := energy_decay hb hp hp'
  obtain ⟨T,hT⟩ := tail_norm (h.and (((tail_green hb).eventually (eventually_gt_atTop 0)).and
    (tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1))))
  have hloc := (local_grad_sq_integrable (hb.trial_local hp hp' hs) T).sub (ref_int hp hp' T)
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0:ℂ) T)]
  refine IntegrableOn.union hloc ?_
  have hi : Integrable (fun z : ℂ => (1 + ‖z‖^2)^(-(3:ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by rw [Complex.finrank_real_complex];norm_num)
  refine ((hi.const_mul (8*C)).integrableOn (s:=(closedBall (0:ℂ) T)ᶜ)).mono' ?_ ?_
  · exact (((meas_grad _).norm.pow_const 2).sub ((meas_grad _).norm.pow_const 2)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl,
    ae_restrict_of_ae (off_seam hb b_continuous)] with z hz hne
  have ht : T < ‖z‖ := by simpa [mem_closedBall] using hz
  obtain ⟨hv,hg,hR⟩ := hT z ht
  rw [Real.norm_eq_abs]
  exact integrable_inf hR (hv (hne hg))

#print axioms Balanced.energy_diff_int
end Split509
