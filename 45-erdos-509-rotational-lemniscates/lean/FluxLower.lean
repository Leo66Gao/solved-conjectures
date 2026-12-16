import FluxAxis
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}


lemma derivative_size {R u v C : ℝ} (hR : 1 ≤ R) (hv : |v| * R ≤ 1) (h : |u-v| * R^2 ≤ C) :
    |u| * R ≤ C + 1 := by
  have h0 := zero_le_one.trans hR
  have hc := mul_le_mul_of_nonneg_left (show R ≤ R^2 by nlinarith) (abs_nonneg (u-v))
  have hk := abs_sub_le u v 0
  simp only [sub_zero] at hk
  linarith [mul_le_mul_of_nonneg_right hk h0]

lemma deriv_shift {u v w R A B : ℝ} (ha : |u-v| *R^2 ≤ A) (hb : |w-v| *R^2 ≤ B) :
    |u-w| *R^2 ≤ A+B := by
  rw [abs_sub_comm w v] at hb
  linarith [mul_le_mul_of_nonneg_right (abs_sub_le u v w) (sq_nonneg R)]

/-- Bound the derivative error caused by the multiplier g / b. -/
lemma quot_err {R g a b dg da db dt L A B C D E : ℝ}
    (hR : 1 ≤ R) (hb : 1 ≤ b) (ha : |a/b| ≤ A)
    (hg : |g-b| * R^2 ≤ B) (h1 : |dg-L| * R^2 ≤ C) (h2 : |da-L| * R^2 ≤ D)
    (h3 : |db-L| * R^2 ≤ E) (h4 : |L| * R ≤ 1)
    (he : b*dt + (g*a/b)*db = g*da + a*dg) :
    |dt-L| * R^2 ≤ D + (B*(D+1) + A*(C+E) + B*A*(E+1)) := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have h0 : 0 ≤ A := (abs_nonneg _).trans ha
  have hj : 0 ≤ B := le_trans (by positivity) hg
  have hg' : |(g-b)/b| * R^2 ≤ B := by
    rw [abs_div, abs_of_pos hb']
    exact (mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hb) (sq_nonneg _)).trans hg
  have hda := (le_mul_of_one_le_right (abs_nonneg _) hR).trans (derivative_size hR h4 h2)
  have hdb := (le_mul_of_one_le_right (abs_nonneg _) hR).trans (derivative_size hR h4 h3)
  have hdg := deriv_shift h1 h3
  have h5 : dt-da = ((g-b)/b) * da + (a/b) * (dg-db) - ((g-b)/b)*(a/b)*db := by
    field_simp at he ⊢
    linear_combination he
  have he' : |dt-da| *R^2 ≤ B*(D+1) + A*(C+E) + B*A*(E+1) := by
    rw [h5]
    refine le_trans (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
      (add_le_add_left (abs_add_le _ _) _)) (sq_nonneg _)) ?_
    rw [add_mul,add_mul,abs_mul,abs_mul,abs_mul,abs_mul]
    have hda' := mul_le_mul hg' hda (abs_nonneg _) hj
    have hdb' := mul_le_mul (mul_le_mul hg' ha (abs_nonneg _) hj) hdb (abs_nonneg _) (mul_nonneg hj h0)
    have hdg' := mul_le_mul ha hdg (by positivity) h0
    linarith
  linarith [mul_le_mul_of_nonneg_right (abs_sub_le dt da L) (sq_nonneg R)]

lemma left_err {g a b : ℂ → ℝ} (hg : DifferentiableAt ℝ g z)
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (hb' : b z ≠ 0) (e : ℂ) :
    b z * ed e (g*a/b) z + (g z * a z / b z) * ed e b z =
    g z * ed e a z + a z * ed e g z := by
  have he : b * (g*a/b) =ᶠ[𝓝 z] g*a := by
    filter_upwards [hb.continuousAt.eventually_ne hb'] with w hw
    simp only [Pi.mul_apply, Pi.div_apply, mul_div_cancel₀ _ hw]
  have h : ed e (b * (g*a/b)) z = ed e (g*a) z := by rw [ed,ed,he.fderiv_eq]
  rw [ed_product e hb (show DifferentiableAt ℝ (g*a/b) z by
    rw [div_eq_mul_inv]; exact (hg.mul ha).mul (hb.inv hb')),ed_product e hg ha] at h
  exact h

lemma tail_norm {P : ℂ → Prop} (h : ∀ᶠ z : ℂ in cobounded ℂ, P z) :
    ∃ B : ℝ, ∀ z : ℂ, B < ‖z‖ → P z := by
  have hb : IsBounded {z : ℂ | P z}ᶜ := by
    rw [isBounded_def, compl_compl]; exact h
  obtain ⟨B,hB⟩ := hb.exists_norm_le
  exact ⟨B, fun z hz => by by_contra ht; exact (hB z ht).not_gt hz⟩

lemma tail_green (hb : Balanced q r) : Tendsto (green q r) (cobounded ℂ) atTop := by
  obtain ⟨C,_,h⟩ := hb.green_decay
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [h, tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop (E:=ℂ))).eventually
      (eventually_ge_atTop (A+C))] with z hz hz' hA
  change A + C ≤ log ‖z‖ at hA
  have hu := (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hz' (n:=2))).trans hz
  linarith [(abs_le.mp hu).1]

lemma lower_decay (hb : Balanced q r) (hp : -2 < p) :
    ∃ K > (0:ℝ), ∀ᶠ z : ℂ in cobounded ℂ, green q r z < b z.re →
    ∀ e : ℂ, ‖e‖ ≤ 1 → |ed e (trialC q r p) z - ed e logN z| * ‖z‖^2 ≤ K := by
  obtain ⟨B,hB,hbnd⟩ := hb.green_decay
  obtain ⟨C,hC,hc⟩ := hb.green_grad
  obtain ⟨M,hM,hm⟩ := ref_decay hp
  obtain ⟨N,hN,hn⟩ := ref_decay (show (-2:ℝ) < 2 by norm_num)
  obtain ⟨T,hT⟩ := tail_norm (hm.and hn)
  let A := 1 + (M+N)
  let D := 4*M + 3*B + 1
  let E := 4*N + 3*B + 1
  let K := D + (B*(D+1) + A*(C+E) + B*A*(E+1))
  have hd : 0 < D := by unfold D; positivity
  have he : 0 < E := by unfold E; positivity
  have ha : 0 < A := by unfold A; positivity
  have hK : D ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K,hd.trans_le hK,?_⟩
  filter_upwards [hbnd,hc,(tail_green hb).eventually (eventually_ge_atTop 3),
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (2*B+1)),
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (2*T))] with z h1 h2 hg hR ht
  intro hl e hle
  obtain ⟨hx,hx',hi,hi',hgb⟩ := lower_geometry hB hR hg h1 hl
  obtain ⟨⟨hf,hf',hf''⟩,⟨hb0,hb0',hb0''⟩⟩ := hT (pr z) (by rw [pr_norm]; linarith)
  have hdy := axis_decay hx hx' hi hi' hf hf'' hle
  have hdb := axis_decay hx hx' hi hi' hb0 hb0'' hle
  have hdc := dir_bound h2 hle
  have hr : 1 ≤ ‖z‖ := by linarith
  have hbl : 1 ≤ axis 2 z := by rw [← b_axis]; linarith
  have hbl' := zero_lt_one.trans_le hbl
  have hq : |axis p z / axis 2 z| ≤ A := by
    have hu : |axis p z - axis 2 z| ≤ M+N :=
      (abs_sub_le (refC p (pr z)) (logN (pr z)) (refC 2 (pr z))).trans
        (add_le_add hf' (by rwa [abs_sub_comm]))
    rw [abs_div, abs_of_pos hbl', div_le_iff₀ hbl']
    unfold A
    rw [add_mul, one_mul]
    have h := abs_sub_le (axis p z) (axis 2 z) 0
    rw [sub_zero, sub_zero, abs_of_pos hbl'] at h
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ M+N) hbl]
  have hev : ∀ᶠ w : ℂ in 𝓝 z, green q r w < b w.re :=
    (green_continuous q hb.radius).continuousAt.eventually_lt
      (b_continuous.comp Complex.continuous_re).continuousAt hl
  by_cases hx2 : z.re < -2
  · have heq : trialC q r p =ᶠ[𝓝 z] (green q r * axis p / axis 2) := by
      filter_upwards [hev, Complex.continuous_re.continuousAt.eventually
        (gt_mem_nhds hx2)] with w hw hw'
      rw [trialC, F, if_neg (not_le.mpr hw), if_pos hw', u_axis hp, b_axis]
      rfl
    have hdg := ((green_off hb.radius).harmonic z (by linarith)).1.differentiableAt (by norm_num)
    have hleft := left_err hdg (hf.comp z pr.differentiableAt) (hb0.comp z pr.differentiableAt) hbl'.ne' e
    rw [b_axis] at hgb
    have heq' : ed e (trialC q r p) z = ed e (green q r * axis p / axis 2) z :=
      congrArg (fun L : ℂ →L[ℝ] ℝ => L e) heq.fderiv_eq
    rw [heq']
    exact quot_err hr hbl hq hgb hdc hdy hdb (dir_log_bd (zero_lt_one.trans_le hr) hle) hleft
  · have hx2' : -2 < z.re := by
      exact lt_of_le_of_ne (not_lt.mp hx2) (by intro h; rw [← h] at hx; norm_num at hx)
    have heq : trialC q r p =ᶠ[𝓝 z] axis p := by
      filter_upwards [hev, Complex.continuous_re.continuousAt.eventually
        (lt_mem_nhds hx2')] with w hw hw'
      rw [trialC, F, if_neg (not_le.mpr hw), if_neg (not_lt.mpr hw'.le), u_axis hp]
    have heq' : ed e (trialC q r p) z = ed e (axis p) z :=
      congrArg (fun L : ℂ →L[ℝ] ℝ => L e) heq.fderiv_eq
    rw [heq']
    exact hdy.trans hK

#print axioms lower_decay
end Flux
end Split509
