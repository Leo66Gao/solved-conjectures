import RegLeft
import WeakParity
import TrialInfinity
/-!
Estimates on the two remote transition layers of the energy cutoff.
-/
open Set Real Filter Topology MeasureTheory Metric
open scoped ContDiff
noncomputable section
namespace Split509.Chart
open Weak
variable {p x s R K S : ℝ}

lemma width_far (hK : 10 ≤ K) (hS : 1 ≤ S) (hx : K * exp S ≤ |x|) :
    S + 1 < b x := by
  have he : exp 1 ≤ 4 := by
    have hh := exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)
    rw [show (1:ℝ) = 1/2 + 1/2 by norm_num,exp_add]
    nlinarith [exp_pos (1/2)]
  have he' : exp S * exp 1 ≤ exp S * 4 := mul_le_mul_of_nonneg_left he (exp_pos S).le
  by_contra! h
  have hw := upper_abscissa h
  rw [cosh_eq,exp_add] at hw
  linarith [exp_le_one_iff.mpr (show -(S + 1) ≤ 0 by linarith),add_one_le_exp S,
    mul_le_mul_of_nonneg_right hK (exp_pos S).le]

theorem side_tail (hp : -2 < p) (hp' : p < 2) {K:ℝ} (hK : 10 ≤ K) :
    ∃ C>0, ∀ᶠ S : ℝ in atTop, ∀ u : Pt, K * exp S ≤ |u.1| → 0 ≤ u.2 → u.2 ≤ S+1 →
      |A p u| ≤ C/(K * exp S)^2 ∧ |L p u| ≤ C/(K * exp S) ∧ |M p u| ≤ C := by
  obtain ⟨C,hC,R,_,h⟩ := lower_tail hp hp'
  have hk : 1 ≤ K := by linarith
  have hk' : 0 < K := by linarith
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 1,tendsto_exp_atTop.eventually (eventually_ge_atTop R)]
    with S hS hR
  rintro ⟨x,s⟩ hx hs hu
  have hw := width_far hK hS hx
  have hh : R ≤ |x| := (hR.trans (le_mul_of_one_le_left (exp_pos S).le hk)).trans hx
  obtain ⟨ha,hl,hm⟩ := h hh hs (lt_of_le_of_lt hu hw)
  refine ⟨ha.trans (div_le_div_of_nonneg_left hC.le (by positivity)
    (pow_le_pow_left₀ (by positivity) hx 2)),
    hl.trans (div_le_div_of_nonneg_left hC.le (by positivity)
      (hx.trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith)))),hm⟩

lemma high_layer (hp : -2 < p) (hp' : p < 2) :
    ∃ C>0, ∀ᶠ S : ℝ in atTop, ∀ {x s : ℝ}, S ≤ s → b x ≤ s →
      |A p (x,s)| ≤ C/(exp S * S) ∧ |L p (x,s)| ≤ C/(exp S * S) := by
  obtain ⟨D,hD,T,h⟩ := high_tail hp hp'
  refine ⟨D^2+2*D*(D+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop T] with S hS hT
  intro x s hs hb
  obtain ⟨_,ha,hv⟩ := h (hT.trans hs) hb
  have hs' : 0 ≤ s := by linarith
  have hS' : 0 < S := by linarith
  have ht := exp_le_one_iff.mpr (neg_nonpos.mpr hs')
  have hv' : |ds (high p) (x,s)| ≤ D + 1 := by
    linarith [mul_le_of_le_one_right hD.le ht,abs_sub_abs_le_abs_sub (ds (high p) (x,s)) 1,
      abs_one (α:=ℝ)]
  have ha' : |dx (high p) (x,s)| ≤ D := ha.trans (mul_le_of_le_one_right hD.le
    (by nlinarith [exp_pos (-s)]))
  have hu : exp S * S ≤ exp s ^ 2 := by
    rw [sq]
    exact mul_le_mul (exp_le_exp.mpr hs) (by linarith [add_one_le_exp s]) hS'.le (exp_pos _).le
  have ha'' : |dx (high p) (x,s)| * (exp S * S) ≤ D := by
    rw [exp_neg,inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity)] at ha
    exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans ha
  simp only [A,L,branch,if_pos hb,abs_pow,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul ha' ha'' (by positivity) hD.le,sq_nonneg D]
  · rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul ha'' hv' (by positivity) hD.le,sq_nonneg D]

theorem top_tail (hp : -2 < p) (hp' : p < 2) :
    ∃ C>0, ∀ᶠ S : ℝ in atTop, ∀ u : Pt, S ≤ u.2 →
      |A p u| ≤ C/(exp S * S) ∧ |L p u| ≤ C/(exp S * S) := by
  obtain ⟨D,hD,h⟩ := high_layer hp hp'
  obtain ⟨C,hC,R,_,hl⟩ := lower_tail hp hp'
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0,tendsto_exp_atTop.eventually (eventually_ge_atTop R)]
    with S ht hS hR
  rintro ⟨x,s⟩ hs
  change S ≤ s at hs
  rcases le_or_gt (b x) s with hb|hb
  · obtain ⟨ha,hl⟩ := ht hs hb
    have hh := div_le_div_of_nonneg_right (by linarith : D ≤ C+D)
      (by positivity : 0 ≤ exp S * S)
    exact ⟨ha.trans hh,hl.trans hh⟩
  have hx := (exp_le_exp.mpr (hs.trans hb.le)).trans
    (b_small ((hS.trans_le hs).trans hb))
  obtain ⟨ha,hl,_⟩ := hl (hR.trans hx) (hS.le.trans hs) hb
  have hh := div_le_div_of_nonneg_right (by linarith : C ≤ C+D)
    (by positivity : 0 ≤ exp S * S)
  refine ⟨ha.trans ((div_le_div_of_nonneg_left hC.le (by positivity) ?_).trans hh),
    hl.trans ((div_le_div_of_nonneg_left hC.le (by positivity) ?_).trans hh)⟩
  · rw [sq]
    exact mul_le_mul hx (by linarith [add_one_le_exp S]) hS.le (abs_nonneg x)
  exact mul_le_mul hx (hs.trans hb.le) hS.le (abs_nonneg x)

#print axioms side_tail
#print axioms top_tail
end Split509.Chart
