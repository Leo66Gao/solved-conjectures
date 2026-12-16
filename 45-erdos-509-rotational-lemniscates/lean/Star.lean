import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory Set Real
noncomputable section
namespace Split509

def pair (w : ℝ → ℝ → ℝ) (x y r θ : ℝ) : ℝ :=
  w (x+r*cos θ) (y+r*sin θ) + w (x+r*cos θ) (y-r*sin θ)

/-- Local paired circle comparison in the open upper half-plane. -/
def Submean (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < y → ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
    IntervalIntegrable (pair w x y r) volume 0 π ∧
    2*π*w x y ≤ ∫ θ in (0:ℝ)..π, pair w x y r θ

def barrier (x y : ℝ) := y + 2*y^2 - x^2

theorem barrier_average (x y r : ℝ) :
    (∫ θ in (0:ℝ)..π, pair barrier x y r θ) = 2*π*barrier x y + π*r^2 := by
  have he : pair barrier x y r = fun θ =>
      (2*barrier x y + 4*r^2) + (-4*x*r)*cos θ + (-6*r^2)*cos θ^2 := by
    funext θ
    unfold pair barrier
    rw [show (y+r*sin θ + 2*(y+r*sin θ)^2 - (x+r*cos θ)^2 +
      (y-r*sin θ + 2*(y-r*sin θ)^2 - (x+r*cos θ)^2)) =
      2*(y+2*y^2-x^2) + 4*r^2*(sin θ^2+cos θ^2) - 4*x*r*cos θ - 6*r^2*cos θ^2 by ring,
      sin_sq_add_cos_sq]
    ring
  rw [he, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos, integral_cos_sq]
  · simp [smul_eq_mul]; ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem no_contact {w : ℝ → ℝ → ℝ} (hm : Submean w) {x y c δ : ℝ}
    (hy : 0 < y) (hc : 0 < c) (hδ : 0 < δ)
    (maxi : ∀ u v : ℝ, |u-x| ≤ δ → |v-y| ≤ δ →
      w u v + c*barrier u v ≤ w x y + c*barrier x y) : False := by
  obtain ⟨r, hr, hrd, hi, hmean⟩ := hm x y hy δ hδ
  have hb : IntervalIntegrable (fun θ => c*pair barrier x y r θ) volume 0 π := by
    apply Continuous.intervalIntegrable
    unfold pair barrier
    fun_prop
  have hle : (∫ θ in (0:ℝ)..π, pair w x y r θ + c*pair barrier x y r θ) ≤
      ∫ _θ in (0:ℝ)..π, 2*(w x y + c*barrier x y) := by
    apply intervalIntegral.integral_mono_on pi_pos.le (hi.add hb) intervalIntegrable_const
    intro θ _
    have hx : |x+r*cos θ-x| ≤ δ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le (abs_cos_le_one θ)).trans hrd.le
    have hu : |y+r*sin θ-y| ≤ δ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le (abs_sin_le_one θ)).trans hrd.le
    have hv : |y-r*sin θ-y| ≤ δ := by
      rwa [show y-r*sin θ-y = -(y+r*sin θ-y) by ring, abs_neg]
    unfold pair
    linarith [maxi _ _ hx hu, maxi _ _ hx hv]
  rw [intervalIntegral.integral_add hi hb, intervalIntegral.integral_const_mul,
    barrier_average, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  linarith [mul_pos (mul_pos hc pi_pos) (sq_pos_of_pos hr)]

/-- Rectangle centred horizontally at the origin. Translate its centre
    to the vertical line of interest. Only boundary data are assumed. -/
theorem rectangle {w : ℝ → ℝ → ℝ} (hm : Submean w) {M c R : ℝ}
    (hc : 0 < c) (hR : 0 < R)
    (cont : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2) (Icc (-R,0) (R,R)))
    (base : ∀ x, w x 0 ≤ M)
    (outer : ∀ x y, -R ≤ x → x ≤ R → 0 ≤ y → y ≤ R →
      (x = -R ∨ x = R ∨ y = R) → w x y ≤ M/2)
    (small : c*(R+2*R^2) ≤ M/2)
    {t : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) :
    w 0 t + c*(t+2*t^2) ≤ M := by
  let F : ℝ × ℝ → ℝ := fun z => w z.1 z.2 + c*barrier z.1 z.2
  have hF : ContinuousOn F (Icc (-R,0) (R,R)) := by
    apply cont.add
    apply Continuous.continuousOn
    unfold barrier
    fun_prop
  have hm0 : ((0,t) : ℝ × ℝ) ∈ Icc (-R,0) (R,R) :=
    ⟨⟨neg_nonpos.mpr hR.le,ht⟩,⟨hR.le,htR⟩⟩
  obtain ⟨⟨x,y⟩, ⟨⟨hxl,hyl⟩,hxr,hyr⟩, hx⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨_,hm0⟩ hF
  have htop : F (x,y) ≤ M := by
    change w x y + c*barrier x y ≤ M
    by_cases h : y = 0
    · subst y
      simp only [barrier, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        mul_zero, add_zero, zero_sub, mul_neg]
      linarith [base x, mul_nonneg hc.le (sq_nonneg x)]
    by_cases ho : x = -R ∨ x = R ∨ y = R
    · have hq : barrier x y ≤ R+2*R^2 := by
        unfold barrier
        nlinarith [sq_nonneg x]
      linarith [outer x y hxl hxr hyl hyr ho, mul_le_mul_of_nonneg_left hq hc.le]
    push Not at ho
    have h1 : -R < x := lt_of_le_of_ne hxl ho.1.symm
    have h2 : x < R := lt_of_le_of_ne hxr ho.2.1
    have h3 : 0 < y := lt_of_le_of_ne hyl (Ne.symm h)
    have h4 : y < R := lt_of_le_of_ne hyr ho.2.2
    let δ := min (min (x+R) (R-x)) (min y (R-y))
    have hδ : 0 < δ := by
      simp only [δ,lt_min_iff]; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    exfalso
    refine no_contact hm (x := x) (lt_of_le_of_ne hyl (Ne.symm h)) hc hδ ?_
    intro u v hu hv
    have hd : δ ≤ x+R ∧ δ ≤ R-x ∧ δ ≤ y ∧ δ ≤ R-y := by
      simp only [δ, min_le_iff]; aesop
    rw [abs_le] at hu hv
    apply hx (a := (u,v))
    exact ⟨⟨by change -R ≤ u; linarith, by change 0 ≤ v; linarith⟩,
      by change u ≤ R; linarith, by change v ≤ R; linarith⟩
  simpa [F,barrier] using (hx hm0).trans htop

/-- L is the paired integrand at θ and -θ, before translating v.
    The second hypothesis is the rearrangement bound at a fixed angle. -/
theorem paired_submean (w : ℝ → ℝ → ℝ) (x y r : ℝ) (q : ℝ → ℝ)
    (L : ℝ → ℝ → ℝ) (hq : Integrable q) (he : w x y = ∫ v, q v)
    (hi : Integrable (Function.uncurry L)
       (volume.prod (volume.restrict (Ioc 0 π))))
    (hm : ∀ v, 2*π*q v ≤ ∫ θ in (0:ℝ)..π, L v θ)
    (ht : ∀ θ ∈ Ioc 0 π, (∫ v, L v θ) ≤ pair w x y r θ)
    (hp : IntervalIntegrable (pair w x y r) volume 0 π) :
    2*π*w x y ≤ ∫ θ in (0:ℝ)..π, pair w x y r θ := by
  rw [he, ← integral_const_mul, intervalIntegral.integral_of_le pi_pos.le]
  simp_rw [intervalIntegral.integral_of_le pi_pos.le] at hm
  refine (integral_mono (hq.const_mul (2*π)) hi.integral_prod_left hm).trans ?_
  change (∫ v, ∫ θ in Ioc 0 π, L v θ) ≤ _
  rw [integral_integral_swap hi]
  exact setIntegral_mono_on hi.integral_prod_right hp.1 measurableSet_Ioc ht

/-- A zero on the vertical line would provide arbitrarily cheap trial
    intervals by continuity. The linear deficit rules them out. -/
theorem excludes_zero {w : ℝ → ℝ → ℝ} {M c R : ℝ} (hc : 0 < c)
    (bound : ∀ t, 0 ≤ t → t ≤ R → w 0 t + c*(t+2*t^2) ≤ M)
    (trial : ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t ≤ R ∧ M - w 0 t ≤ ε*t) :
    False := by
  obtain ⟨t,ht,hr,h⟩ := trial (c/2) (by linarith)
  linarith [bound t ht.le hr, mul_pos hc ht, mul_pos hc (sq_pos_of_pos ht)]

#print axioms paired_submean
#print axioms excludes_zero
#print axioms barrier_average
#print axioms no_contact
#print axioms rectangle
end Split509
