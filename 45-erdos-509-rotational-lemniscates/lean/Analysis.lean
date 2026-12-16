import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Filter Topology MeasureTheory Set
noncomputable section
namespace Split509

/- The hypotheses in these lemmas represent the traces and smooth derivatives
   of the manuscript. They do not assert existence of Green functions. -/

theorem energy_square (fx fs hx hy px : ℝ) :
    (fx + fs*hx)^2 + (fs*hy)^2 =
      fs^2*(hx^2+hy^2) + px*hx + (2*fs*fx-px)*hx + fx^2 := by ring

theorem upper_density (xx xs ss gx gy : ℝ)
    (harm : xx + 2*gx*xs + (gx^2+gy^2)*ss = 0) :
    2*(xs^2-ss*xx) = 2*((xs+gx*ss)^2+gy^2*ss^2) ∧ 0 ≤ 2*(xs^2-ss*xx) := by
  have he : 2*(xs^2-ss*xx) = 2*((xs+gx*ss)^2+gy^2*ss^2) := by
    rw [show xx = -(2*gx*xs + (gx^2+gy^2)*ss) by linarith]
    ring
  exact ⟨he, by rw [he]; positivity⟩

/-- Continuity of J across s=b, using only tangential first derivatives. -/
theorem match_J (u v X Y b px py qx qy : ℝ)
    (hF : X + b*u = Y + b*v)
    (hP : px + b*u^2 = py + b*v^2)
    (hQ : qx + b*(2*u*X-px) = qy + b*(2*v*Y-py)) :
    X^2 - qx = Y^2 - qy := by
  rw [show qx = qy + b*(2*v*Y-py) - b*(2*u*X-px) by linarith,
      show px = py + b*v^2 - b*u^2 by linarith,
      show X = Y + b*v - b*u by linarith]
  ring

/-- u,v are F_s on the upper and lower sides. B is b'' and t is b'. -/
theorem jump_Js (u v t B X Y i j k l P Q : ℝ)
    (hb : B ≤ 0)
    (upper : X + 2*t*i + t^2*k = 0)
    (traceF : X + 2*t*i + t^2*k + B*u = Y + 2*t*j + t^2*l + B*v)
    (traceP : P + 4*t*u*i + 2*t^2*u*k + B*u^2 =
              Q + 4*t*v*j + 2*t^2*v*l + B*v^2) :
    (P-2*u*X) - (Q-2*v*Y) = -B*(u-v)^2 ∧ 0 ≤ (P-2*u*X) - (Q-2*v*Y) := by
  have he : (P-2*u*X) - (Q-2*v*Y) = -B*(u-v)^2 := by
    rw [show P = Q + 4*t*v*j + 2*t^2*v*l + B*v^2 -
          (4*t*u*i + 2*t^2*u*k + B*u^2) by linarith,
        show Y = B*u - 2*t*j - t^2*l - B*v by linarith,
        show X = -2*t*i - t^2*k by linarith]
    ring
  exact ⟨he, by rw [he]; exact mul_nonneg (neg_nonneg.mpr hb) (sq_nonneg _)⟩

/-- The fundamental theorem with an internal jump. The input functions L and R
    include their respective one-sided traces at b. -/
theorem jump_integral {L R ρ : ℝ → ℝ} {s b : ℝ} (hs : s ≤ b)
    (hc : ContinuousOn L (Icc s b)) (hr : ContinuousWithinAt R (Ici b) b)
    (dl : ∀ x ∈ Ioo s b, HasDerivAt L (ρ x) x)
    (dr : ∀ x ∈ Ioi b, HasDerivAt R (ρ x) x)
    (hi : IntegrableOn ρ (Ioi s)) (hz : Tendsto R atTop (𝓝 0)) :
    (∫ x in Ioi s, ρ x) + (R b - L b) = -L s := by
  have hl := hi.mono_set (show Ioc s b ⊆ Ioi s from fun _ h => h.1)
  have ht := hi.mono_set (Ioi_subset_Ioi hs)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hc dl
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr hl)
  rw [intervalIntegral.integral_of_le hs] at h1
  have h2 := integral_Ioi_of_hasDerivAt_of_tendsto hr dr ht hz
  have he : Ioi s = Ioc s b ∪ Ioi b := by
    ext x; simp; grind
  rw [he, setIntegral_union (by exact disjoint_left.mpr fun _ h k => (not_lt.mpr h.2) k)
    measurableSet_Ioi hl ht, h1, h2]
  ring

def moment (J V : ℝ → ℝ) (s u : ℝ) := (u-s)*V u - J u

theorem moment_deriv {J V : ℝ → ℝ} {s u ρ : ℝ}
    (hj : HasDerivAt J (V u) u) (hv : HasDerivAt V ρ u) :
    HasDerivAt (moment J V s) ((u-s)*ρ) u := by
  unfold moment
  convert! (((hasDerivAt_id' u).sub_const s).mul hv).sub hj using 1
  ring

/-- Formula (10), including the atom, for s ≤ b. The two derivative
    functions V and W are the one-sided first derivatives of J. -/
theorem remainder_below {J V W ρ : ℝ → ℝ} {s b : ℝ} (hs : s ≤ b)
    (hc : ContinuousOn (moment J V s) (Icc s b))
    (hr : ContinuousWithinAt (moment J W s) (Ici b) b)
    (dl : ∀ x ∈ Ioo s b, HasDerivAt J (V x) x ∧ HasDerivAt V (ρ x) x)
    (dr : ∀ x ∈ Ioi b, HasDerivAt J (W x) x ∧ HasDerivAt W (ρ x) x)
    (hi : IntegrableOn (fun u => (u-s)*ρ u) (Ioi s))
    (hz : Tendsto (moment J W s) atTop (𝓝 0)) :
    J s = (∫ u in Ioi s, (u-s)*ρ u) + (b-s)*(W b - V b) := by
  have h := jump_integral hs hc hr
    (fun x hx => moment_deriv (dl x hx).1 (dl x hx).2)
    (fun x hx => moment_deriv (dr x hx).1 (dr x hx).2) hi hz
  unfold moment at h
  linarith

theorem remainder_above {J W ρ : ℝ → ℝ} {s : ℝ}
    (hr : ContinuousWithinAt (moment J W s) (Ici s) s)
    (dr : ∀ x ∈ Ioi s, HasDerivAt J (W x) x ∧ HasDerivAt W (ρ x) x)
    (hi : IntegrableOn (fun u => (u-s)*ρ u) (Ioi s))
    (hz : Tendsto (moment J W s) atTop (𝓝 0)) :
    J s = ∫ u in Ioi s, (u-s)*ρ u := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hr
    (fun x hx => moment_deriv (dr x hx).1 (dr x hx).2) hi hz]
  simp [moment]

/-- Fubini and integration of the vertical bound against a finite measure. -/
theorem vertical_bound (κ : Measure ℝ) [IsFiniteMeasure κ] (H : ℝ → ℝ → ℝ) (d : ℝ)
    (hi : Integrable (Function.uncurry H) (volume.prod κ))
    (hb : ∀ᵐ u ∂κ, (∫ y, H y u) ≤ d) :
    (∫ y, ∫ u, H y u ∂κ) ≤ d * κ.real univ := by
  rw [integral_integral_swap hi]
  have h := integral_mono_ae hi.integral_prod_right (integrable_const d) hb
  simpa [integral_const, smul_eq_mul, mul_comm, Function.uncurry] using h

/-- Integrate a continuous primitive through a finite set of exceptional points. -/
theorem finite_ftc {F H : ℝ → ℝ} (E : Finset ℝ) (hc : Continuous F)
    (hi : Integrable H) {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Ioo a b, x ∉ E → HasDerivAt F (H x) x) :
    (∫ x in a..b, H x) = F b - F a := by
  classical
  induction E using Finset.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc.continuousOn
      (fun x hx => hd x hx (by simp)) hi.intervalIntegrable
  | @insert c E _ ih =>
    by_cases h : c ∈ Ioo a b
    · have h1 := ih h.1.le (fun x hx he => hd x ⟨hx.1, hx.2.trans h.2⟩
        (by simp [hx.2.ne, he]))
      have h2 := ih h.2.le (fun x hx he => hd x ⟨h.1.trans hx.1, hx.2⟩
        (by simp [hx.1.ne', he]))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (b := c) hi.intervalIntegrable hi.intervalIntegrable, h1, h2]
      ring
    · apply ih hab
      intro x hx he
      have hne : x ≠ c := fun heq => h (heq ▸ hx)
      exact hd x hx (by simp [he,hne])

/-- The two-sided estimate needed at the singular point. t is |x-p|. -/
theorem flux_zero {α : Type} {l : Filter α} {t d e D E : α → ℝ} {C : ℝ}
    (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < t i)
    (hb : ∀ᶠ i in l, |d i| ≤ C*(t i)^2 ∧ |e i| ≤ C*t i ∧
      |D i| ≤ C*(1+|Real.log (t i)|) ∧ |E i| ≤ C / t i) :
    Tendsto (fun i => d i*E i - e i*D i) l (𝓝 0) := by
  have htlog : Tendsto (fun i => t i * Real.log (t i)) l (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_mul_log.tendsto 0).comp ht
  have hz : Tendsto (fun i => C^2 * (2*t i + |t i*Real.log (t i)|)) l (𝓝 0) := by
    simpa using (((ht.const_mul (2 : ℝ)).add htlog.abs).const_mul (C^2))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hz
  filter_upwards [hp, hb] with i h hi
  obtain ⟨h1,h2,h3,h4⟩ := hi
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos h]
  refine (add_le_add (mul_le_mul h1 h4 (abs_nonneg _) ((abs_nonneg _).trans h1))
    (mul_le_mul h2 h3 (abs_nonneg _) ((abs_nonneg _).trans h2))).trans ?_
  apply le_of_eq
  field_simp
  ring

/-- Global cancellation in (12), with primes written as separate functions.
    The values at p are chosen so that the continuous flux is zero there. -/
theorem cancellation (d e f D E H : ℝ → ℝ) (bad : Finset ℝ)
    (hc : Continuous (fun x => d x*E x - e x*D x))
    (hl : Tendsto (fun x => d x*E x - e x*D x) atBot (𝓝 0))
    (hr : Tendsto (fun x => d x*E x - e x*D x) atTop (𝓝 0))
    (hi : Integrable (fun x => d x * H x)) (hj : Integrable (fun x => D x * f x))
    (hd : ∀ x ∉ bad, HasDerivAt d (e x) x ∧ HasDerivAt e (f x) x ∧
                   HasDerivAt D (E x) x ∧ HasDerivAt E (H x) x) :
    (∫ x, d x*H x) - (∫ x, D x*f x) = 0 := by
  rw [← integral_sub hi hj]
  have h := intervalIntegral_tendsto_integral (hi.sub hj)
    (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id
  apply tendsto_nhds_unique h
  have h0 := hr.sub (hl.comp (tendsto_neg_atTop_atBot (G := ℝ)))
  rw [sub_zero] at h0
  apply h0.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
  symm
  apply finite_ftc bad hc (hi.sub hj) (show -a ≤ a by linarith)
  intro x _ hx
  obtain ⟨h1,h2,h3,h4⟩ := hd x hx
  convert! (h1.mul h4).sub (h2.mul h3) using 1
  simp only [Pi.sub_apply]
  ring

/-- For q the indicator of the minimizing set, a short interval starting at a
    lies inside it and the support ends before R. The positive part is the
    measure gained by taking the union with its translate. -/
theorem translate_gain (q : ℝ → ℝ) (a R h : ℝ) (hh : 0 ≤ h) (ha : a+h ≤ R)
    (inside : ∀ t ∈ Icc a (a+h), q t = 1) (outside : ∀ t ∈ Icc R (R+h), q t = 0)
    (hi : Integrable q) (ht : Integrable (fun t => q (t+h)))
    (hp : Integrable (fun t => max (q t - q (t+h)) 0)) :
    h ≤ ∫ t in a..R, max (q t - q (t+h)) 0 := by
  have hL : (∫ t in a..a+h, q t) = h := by
    rw [intervalIntegral.integral_congr
      (g := fun _ => (1 : ℝ)) (by rw [uIcc_of_le (by linarith)]; exact inside)]
    simp
  have hR : (∫ t in R..R+h, q t) = 0 := by
    rw [intervalIntegral.integral_congr
      (g := fun _ => (0 : ℝ)) (by rw [uIcc_of_le (by linarith)]; exact outside)]
    simp
  have hl := intervalIntegral.integral_add_adjacent_intervals
    (a := a) (b := a+h) (c := R) hi.intervalIntegrable hi.intervalIntegrable
  have hr := intervalIntegral.integral_add_adjacent_intervals
    (a := a+h) (b := R) (c := R+h) hi.intervalIntegrable hi.intervalIntegrable
  calc
    h = ∫ t in a..R, q t - q (t+h) := by
      rw [intervalIntegral.integral_sub hi.intervalIntegrable ht.intervalIntegrable,
        intervalIntegral.integral_comp_add_right]
      linarith
    _ ≤ _ := intervalIntegral.integral_mono_on (by linarith)
      (hi.sub ht).intervalIntegrable hp.intervalIntegrable (fun _ _ => le_max_left _ _)

/-- The energy sandwich after taking the two boundary limits, with W'' = -f. -/
theorem capacity_bound {a c k : ℝ} (ha : 0 < a) (hk : 0 < k)
    {d f D H J : ℝ → ℝ}
    (hi : Integrable J) (hj : Integrable (fun x => d x * H x))
    (major : ∀ᵐ x, J x ≤ d x * H x)
    (cancel : (∫ x, d x*H x) - (∫ x, D x*f x) = 0)
    (energy : k * Real.log (c/a) ≤ (∫ x, J x) - (∫ x, D x*f x)) :
    c ≤ a := by
  by_contra! h
  have hx := Real.log_pos ((one_lt_div ha).mpr h)
  linarith [mul_pos hk hx, integral_mono_ae hi hj major]

#print axioms energy_square
#print axioms translate_gain
#print axioms capacity_bound
#print axioms upper_density
#print axioms match_J
#print axioms jump_Js
#print axioms jump_integral
#print axioms remainder_below
#print axioms remainder_above
#print axioms vertical_bound
#print axioms flux_zero
#print axioms cancellation
end Split509
