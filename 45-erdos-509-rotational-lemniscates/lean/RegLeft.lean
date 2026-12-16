import RegPositive
import RegTail
import RegPole
/-!
Left tail of the transplanted tensor. The cancellation in A,L is exposed
by differentiating the trace in x and subtracting the common asymptotic
slope 1. Keeping the resulting extra factor 1/b(x) in L is essential.
-/
open Set Real Filter Topology MeasureTheory Metric
open scoped ContDiff
noncomputable section
namespace Split509.Chart
open Weak
variable {p x s R : ℝ}

lemma b_d_bound (hx : 4 ≤ |x|) : |deriv b x| * |x| ≤ 2 := by
  have hx' : 2 < |x| := by linarith
  have hn : xy x 0 ∉ slit := by simp [slit,hx']
  have hu := slit_deriv_bound hn
  have hr : ‖xy x 0‖ = |x| := by simp
  have ha := norm_sub_norm_le (xy x 0) 2
  have hb := norm_sub_norm_le (xy x 0) (-2)
  rw [hr] at ha hb
  norm_num only [norm_neg,sub_neg_eq_add,Complex.norm_ofNat] at ha hb
  have hv : |x| ^ 2 ≤ 4 * (‖xy x 0 + 2‖ * ‖xy x 0 - 2‖) := by
    have hh := mul_le_mul (by linarith : |x|/2 ≤ ‖xy x 0 + 2‖)
      (by linarith : |x|/2 ≤ ‖xy x 0 - 2‖) (by positivity) (norm_nonneg _)
    linarith
  have hd : |deriv b x| ≤ ‖fderiv ℝ slitGreen (xy x 0)‖ := by
    rw [b_dx hx',ed,← Real.norm_eq_abs]
    simpa using (fderiv ℝ slitGreen (xy x 0)).le_opNorm 1
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow]
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hd 2) hv (by positivity)
    (sq_nonneg _))
  linarith

lemma b_big (T : ℝ) (hx : exp T + 1 ≤ |x|) : T ≤ b x := by
  apply exp_le_exp.mp
  have hh := upper_abscissa (x:=x) le_rfl
  rw [cosh_eq] at hh
  linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ b x from G_nonneg x 0))]

lemma b_small_exp (x : ℝ) : |x| * exp (-b x) ≤ 2 ∧ b x * exp (-b x) ≤ 1 := by
  have hh := upper_abscissa (x:=x) le_rfl
  have hb : 0 ≤ b x := G_nonneg _ 0
  rw [cosh_eq] at hh
  rw [exp_neg]
  constructor
  · rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hb),add_one_le_exp (b x)]
  · rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (b x)]

lemma high_value_bound (hp : -2 < p) (hp' : p < 2) :
    ∃ C > (0:ℝ), ∃ T : ℝ, ∀ {x s : ℝ}, T ≤ s → b x ≤ s → |high p (x,s)-s| ≤ C := by
  let C := |germ p 0| + 1
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp
    ((germ_smooth hp).continuousAt.abs.eventually
      (gt_mem_nhds (show |germ p 0| < C by unfold C;linarith)))
  have ht : Tendsto (fun s => 2 * exp (-s)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul (2:ℝ)
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds hε)))
  refine ⟨C,hc,T,?_⟩
  intro x s hs hb
  have h' := h (y := compress (x,s)) (by rw [dist_zero_right];exact (compress_bound hb).trans_lt (hT s hs).2)
  rw [high_asym hp hp' hb (hT s hs).1,asym];dsimp only;rw [add_sub_cancel_left]
  exact h'.le

lemma trace_bounds (hp : -2 < p) (hp' : p < 2) :
    ∃ C > (1:ℝ), ∃ R > (1:ℝ), ∀ {x : ℝ}, R ≤ |x| →
      4 ≤ |x| ∧ 1 ≤ b x ∧ |high p (x,b x) - b x| ≤ C ∧
        |dx (high p) (x,b x)| * |x| * b x ≤ C ∧ |ds (high p) (x,b x) - 1| * b x ≤ C := by
  obtain ⟨A,hA,T,hT⟩ := high_tail hp hp'
  obtain ⟨B,hB,S,hS⟩ := high_value_bound hp hp'
  let t := max (max T S) 1
  refine ⟨2*A+B+1,by linarith,max 4 (exp t + 1),by linarith [le_max_left (4:ℝ) (exp t + 1)],?_⟩
  intro x hx
  obtain ⟨hx,hx'⟩ := max_le_iff.mp hx
  obtain ⟨⟨ht,hs⟩,hb⟩ := (and_congr_left' max_le_iff).mp (max_le_iff.mp (b_big t hx'))
  have hb' : 0 ≤ b x := by linarith
  obtain ⟨_,h₁,h₂⟩ := hT ht le_rfl
  obtain ⟨he,hf⟩ := b_small_exp x
  refine ⟨hx,hb,(hS hs le_rfl).trans (by linarith),?_,?_⟩
  · have hh := mul_le_mul he hf (by positivity) (by norm_num)
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)) hb').trans ?_
    linarith [mul_le_mul_of_nonneg_left hh hA.le]
  · exact (mul_le_mul_of_nonneg_right h₂ hb').trans
      (by linarith [mul_le_mul_of_nonneg_left hf hA.le])

lemma low_left_jet (hp : -2 < p) (hp' : p < 2) (hx : x ≤ -2) (s : ℝ) :
    dx (low p) (x,s) = s * deriv (leftSlope p) x ∧ ds (low p) (x,s) = leftSlope p x := by
  have hd := (low_smooth hp hp' (le_abs'.mpr (.inl hx)) s).differentiableAt (by simp)
  have he : x < 0 := by linarith
  constructor
  · apply (dx_horizontal hd).unique
    refine (((leftSlope_smooth hp hx).differentiableAt (by simp)).hasDerivAt.const_mul s).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds he] with t ht
    exact if_pos ht
  · rw [← (ds_vertical hd).deriv];simp [low,he]

lemma low_right_jet (hp : -2 < p) (hp' : p < 2) (hx : 2 ≤ x) (s : ℝ) :
    dx (low p) (x,s) = dx (low p) (x,b x) ∧ ds (low p) (x,s) = 0 := by
  have hd (t : ℝ) := (low_smooth hp hp' (hx.trans (le_abs_self _)) t).differentiableAt (by simp)
  have he : 0 < x := by linarith
  constructor
  · apply (dx_horizontal (hd s)).unique
    refine (dx_horizontal (hd (b x))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds he] with t ht
    simp [low,ht.not_gt]
  · rw [← (ds_vertical (hd s)).deriv];simp [low,he.not_gt]

lemma to_one {a v C : ℝ} (hv : 1 ≤ v) (ha : |a - 1| * v ≤ C) : |a| ≤ C + 1 := by
  have hh := (le_mul_of_one_le_right (abs_nonneg _) hv).trans ha
  linarith [abs_sub_abs_le_abs_sub a 1,abs_one (α:=ℝ)]

lemma weighted_sum {a v d X B C : ℝ} (hX : 0 ≤ X) (hB : 0 ≤ B)
    (hd : |d| * X ≤ 2) (ha : |a| * X * B ≤ C) (hv : |v| * B ≤ 2*C) :
    |a + d*v| * X * B ≤ 5*C := by
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (abs_add_le a (d*v)) hX) hB).trans ?_
  rw [abs_mul]
  linarith [mul_le_mul hd hv (by positivity) (by norm_num)]

lemma low_left_scale (hp : -2 < p) (hp' : p < 2) (hx : x ≤ -2)
    (hs : 0 ≤ s) (hu : s ≤ b x) : |dx (low p) (x,s)| ≤ |dx (low p) (x,b x)| := by
  rw [(low_left_jet hp hp' hx s).1,(low_left_jet hp hp' hx (b x)).1,abs_mul,abs_mul,
    abs_of_nonneg hs,abs_of_nonneg (hs.trans hu)]
  exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)

lemma low_bounds (hp : -2 < p) (hp' : p < 2) :
    ∃ C > (1:ℝ), ∃ R > (1:ℝ), ∀ {x s : ℝ}, R ≤ |x| → 0 ≤ s → s < b x →
      |dx (low p) (x,s)| * |x| ≤ 5*C ∧ |ds (low p) (x,s)| ≤ 2*C ∧
        (|dx (low p) (x,s)| * |x| * b x ≤ 5*C ∨ ds (low p) (x,s) = 0) := by
  obtain ⟨C,hC,R,hR,h⟩ := trace_bounds hp hp'
  refine ⟨C,hC,R,hR,?_⟩
  intro x s hx hs hu
  obtain ⟨h₁,hb,hh,hd,hv⟩ := h hx
  have hb' : 0 ≤ b x := by linarith
  have h₀ : 2 < |x| := by linarith
  have he := (crease_traces hp hp' h₀).1
  unfold td at he
  have he' : dx (low p) (x,b x) = dx (high p) (x,b x) +
      deriv b x * (ds (high p) (x,b x) - ds (low p) (x,b x)) := by linear_combination -he
  rcases le_abs'.mp h₀.le with h₂|h₂
  · have hslope : |leftSlope p x - 1| * b x ≤ C := by
      rw [low_trace hp hp' h₀.le,low,if_pos (show x < 0 by linarith)] at hh
      rw [← abs_of_nonneg hb',← abs_mul,mul_comm,mul_sub,mul_one]
      exact hh
    have hu' : |ds (high p) (x,b x) - leftSlope p x| * b x ≤ 2*C := by
      rw [show ds (high p) (x,b x) - leftSlope p x =
         (ds (high p) (x,b x)-1)-(leftSlope p x-1) by ring]
      exact (mul_le_mul_of_nonneg_right (abs_sub _ _) hb').trans (by linarith)
    have hx' : |dx (low p) (x,s)| * |x| * b x ≤ 5*C := by
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (low_left_scale hp hp' h₂ hs hu.le) (abs_nonneg _)) hb').trans ?_
      rw [he',(low_left_jet hp hp' h₂ (b x)).2]
      exact weighted_sum (abs_nonneg _) hb' (b_d_bound h₁) hd hu'
    refine ⟨(le_mul_of_one_le_right (by positivity) hb).trans hx',?_,.inl hx'⟩
    rw [(low_left_jet hp hp' h₂ s).2]
    linarith [to_one hb hslope]
  · have hz := low_right_jet hp hp' h₂ s
    refine ⟨?_,by rw [hz.2,abs_zero];linarith,.inr hz.2⟩
    rw [hz.1,he',(low_right_jet hp hp' h₂ (b x)).2,sub_zero]
    simpa using weighted_sum (abs_nonneg _) (show (0:ℝ) ≤ 1 by norm_num) (b_d_bound h₁)
      (by rw [mul_one];exact (le_mul_of_one_le_right (by positivity) hb).trans hd :
        |dx (high p) (x,b x)| * |x| * 1 ≤ C)
      (by rw [mul_one];linarith [to_one hb hv] : |ds (high p) (x,b x)| * 1 ≤ 2*C)

theorem lower_tail (hp : -2 < p) (hp' : p < 2) :
    ∃ C > (0:ℝ), ∃ R > (1:ℝ), ∀ {x s : ℝ}, R ≤ |x| → 0 ≤ s → s < b x →
      |A p (x,s)| ≤ C / |x|^2 ∧ |L p (x,s)| ≤ C / (|x| * b x) ∧ |M p (x,s)| ≤ C := by
  obtain ⟨C,hC,R,hR,h⟩ := low_bounds hp hp'
  have hc : 0 < C := by linarith
  refine ⟨25*C^2,by positivity,R,hR,?_⟩
  intro x s hx hs hu
  obtain ⟨ha,hv,hl⟩ := h hx hs hu
  have hx' : 0 < |x| := by linarith
  have hb : 0 < b x := hs.trans_lt hu
  simp only [A,L,M,branch,if_neg hu.not_ge,abs_pow,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity),← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) ha 2).trans (by ring_nf;exact le_rfl)
  · rw [le_div_iff₀ (by positivity)]
    rcases hl with h'|h'
    · have hhh := mul_le_mul h' hv (by positivity) (by positivity)
      linarith [sq_nonneg C]
    rw [h'];simp;positivity
  · exact (pow_le_pow_left₀ (abs_nonneg _) hv 2).trans (by nlinarith [sq_nonneg C])

#print axioms low_bounds
#print axioms lower_tail
end Split509.Chart
