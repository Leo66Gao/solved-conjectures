import Variational
import Reduction
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {o w z : ℂ} {r p s x d : ℝ}

lemma radial_slit (z : ℂ) : ‖z‖ ≤ exp (slitGreen z) + 1 := by
  have hh := norm_add_le (z+2) (z-2)
  rw [show z+2+(z-2) = 2*z by ring,norm_mul] at hh
  norm_num at hh
  have hu : cosh (slitGreen z) = major z := cosh_arcosh (major_ge z)
  rw [cosh_eq,major] at hu
  linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (slit_nonneg z))]

lemma upper_radius (hp : -2 < p) (hp' : p < 2) (x y : ℝ) :
    ‖xy x y‖ ≤ ratio p * exp (U p x y) + 3 := by
  have ha : 0 < ratio p := by unfold ratio; linarith
  have hm : |midpoint p| ≤ 2 := by rw [abs_le];unfold midpoint;constructor <;> linarith
  rw [U_is_slit hp]
  have h := radial_slit ((xy x y - (midpoint p : ℂ)) / (ratio p : ℂ))
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,div_le_iff₀ ha] at h
  have hu := norm_le_norm_sub_add (xy x y) (midpoint p : ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at hu
  have hl : ratio p ≤ 1 := by unfold ratio;linarith
  linarith

lemma height_radius (x s : ℝ) :
    exp s - exp (-s) ≤ ‖xy x (height x s)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have he : ‖xy x (height x s)‖^2 = x^2 + height x s ^ 2 := by
    simpa using xy_dist x (height x s) 0
  rw [he,show exp s - exp (-s) = 2*sinh s by rw [sinh_eq]; ring]
  have ht := le_max_left ((4 * cosh s ^ 2 - x^2) * (tanh s)^2) 0
  rw [← Real.sq_sqrt'] at ht
  unfold height
  refine le_trans ?_ (add_le_add (le_refl _) ht)
  rw [tanh_eq_sinh_div_cosh,div_pow,← mul_div_assoc]
  have hc : 0 < cosh s := cosh_pos s
  field_simp
  nlinarith [congrArg (fun q => x^2*q) (cosh_sq s),sq_nonneg x]

lemma b_small (hx : 0 < b x) : exp (b x) ≤ |x| := by
  have ht : 2 < |x| := by
    by_contra! h
    exact hx.ne' ((slit_zero (xy x 0)).mpr (by simp [slit,h]))
  have h : cosh (b x) = major (xy x 0) := cosh_arcosh (major_ge _)
  rw [cosh_eq, major_formula,xy_zero,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
  rcases lt_abs.mp ht with h'|h'
  · rw [abs_of_pos (by linarith : 0 < x - -2),abs_of_pos (by linarith : 0 < x-2)] at h
    linarith [exp_pos (-b x),le_abs_self x]
  · rw [abs_of_neg (by linarith : x - -2 < 0),abs_of_neg (by linarith : x-2 < 0)] at h
    linarith [exp_pos (-b x),neg_le_abs x]

lemma U_lower (hp : -2 < p) (hp' : p < 2) (hd : 0 < d)
    {t y : ℝ} (ht : log (4/(1-exp (-d))) ≤ t)
    (ht' : exp t - 1 ≤ ‖xy x y‖) :
    t - log (ratio p) - d ≤ U p x y := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  have hk : 0 < 1-exp (-d) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
  have hm := (div_le_iff₀ hk).mp ((log_le_iff_le_exp (by positivity)).mp ht)
  rw [← exp_le_exp,sub_eq_add_neg _ d,exp_add,exp_sub,exp_log ha,
    div_mul_eq_mul_div, div_le_iff₀ ha]
  linarith [upper_radius hp hp' x y]

lemma F_lower (hp : -2 < p) (hp' : p < 2) (hd : 0 < d)
    (hs : 0 < s) (hk : -log (ratio p) ≤ s)
    (ht : log (4/(1-exp (-d))) ≤ s)
    (hb : b x ≤ s + d) : s - log (ratio p) - 2*d ≤ F p x s := by
  by_cases h : b x ≤ s
  · rw [F,if_pos h]
    have hu := U_lower (x:=x) (y:=height x s) hp hp' hd ht
      ((sub_le_sub_left (exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)) _).trans (height_radius x s))
    linarith
  rw [F, if_neg h]
  have hb' : 0 < b x := hs.trans (not_le.mp h)
  have he : exp (b x) - 1 ≤ ‖xy x 0‖ := by
    rw [xy_zero,Complex.norm_real,Real.norm_eq_abs]
    linarith [b_small hb']
  have hu := U_lower hp hp' hd (ht.trans (not_le.mp h).le) he
  split_ifs
  · rw [le_div_iff₀ hb']
    nlinarith [mul_le_mul_of_nonneg_left hu hs.le,
      mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr (not_le.mp h).le),
      mul_le_mul_of_nonneg_left hb hs.le,mul_le_mul_of_nonneg_right (not_le.mp h).le hd.le]
  · linarith

lemma to_plane (z : ℂ) : xy z.re z.im = z := by apply Complex.ext <;> simp

lemma scaled_infinity (hm : q.Monic) (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (o : ℂ) (hw : ‖w‖ = r) :
    Tendsto (fun z : ℂ => green (pulled q o w) r z - log ‖z‖) (cobounded ℂ) (𝓝 0) := by
  have hw' : 0 < ‖w‖ := hw.symm ▸ hr
  have hin : Tendsto (fun z : ℂ => w*z+o) (cobounded ℂ) (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    apply tendsto_atTop_mono _
      ((Tendsto.const_mul_atTop hw' (tendsto_norm_cobounded_atTop (E:=ℂ))).atTop_add
        (tendsto_const_nhds (x:=-‖o‖)))
    intro z
    rw [← norm_mul,← sub_eq_add_neg]
    linarith [norm_sub_le (w*z+o) o,show ‖w*z+o-o‖ = ‖w*z‖ by simp]
  have hlog : Tendsto (fun z : ℂ => log ‖w+o*z⁻¹‖) (cobounded ℂ) (𝓝 (log r)) := by
    have hu : Tendsto (fun z : ℂ => w+o*z⁻¹) (cobounded ℂ) (𝓝 w) := by
      simpa using ((tendsto_inv₀_cobounded (α:=ℂ)).const_mul o).const_add w
    exact hw ▸ hu.norm.log hw'.ne'
  have hg := ((green_infinity hm hn hr).comp hin).add hlog
  rw [neg_add_cancel] at hg
  apply hg.congr'
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0),
    (tendsto_norm_atTop_iff_cobounded.mpr hin).eventually (eventually_gt_atTop 0)] with z hz hz'
  have hne := norm_pos_iff.mp hz
  have hq : green (pulled q o w) r z = green q r (w*z+o) := by
    rw [green,pulled_degree (norm_pos_iff.mp hw'),green]
    simp [pulled,eval_comp]
  have hquot : w+o*z⁻¹ = (w*z+o)/z := by field_simp
  rw [Function.comp_apply,hq,hquot,norm_div,log_div hz'.ne' hz.ne']
  ring

def trialC (q : ℂ[X]) (r p : ℝ) (z : ℂ) := F p z.re (green q r z)

theorem trial_lower_at_infinity (hm : q.Monic) (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (o : ℂ) (hw : ‖w‖ = r) (hp : -2 < p) (hp' : p < 2)
    (hd : 0 < d) : ∀ᶠ z : ℂ in cobounded ℂ,
      log ‖z‖ - log (ratio p) - d ≤ trialC (pulled q o w) r p z := by
  let e := d/3
  have he : 0 < e := by unfold e; positivity
  have hs := scaled_infinity hm hn hr o hw
  have ht : Tendsto (green (pulled q o w) r) (cobounded ℂ) atTop := by
    simpa using ((tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop (E:=ℂ))).atTop_add hs)
  filter_upwards [hs.eventually (lt_mem_nhds (show -e < (0:ℝ) by linarith)),
    ht.eventually (eventually_gt_atTop 0),ht.eventually (eventually_ge_atTop (-log (ratio p))),
    ht.eventually (eventually_ge_atTop (log (4/(1-exp (-e)))))] with z hz h0 hk h
  have hb : b z.re ≤ green (pulled q o w) r z + e := by
    rcases le_or_gt (b z.re) 0 with h'|h'
    · linarith
    have hu := (b_small h').trans (Complex.abs_re_le_norm z)
    have hl := log_le_log (exp_pos _) hu
    rw [log_exp] at hl
    linarith
  unfold trialC
  linarith [F_lower hp hp' he h0 hk h hb,show d=3*e by unfold e; ring]
#print axioms trial_lower_at_infinity
end Split509
