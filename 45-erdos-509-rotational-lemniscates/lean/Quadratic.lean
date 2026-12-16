import Normalized
import Mathlib.Analysis.Convex.Deriv
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}

lemma G_near {C : ℝ} (h : x^2+C^2 ≤ 4) : G x v * C ≤ |v| := by
  let t := G x v
  have hc := one_le_cosh t
  have hc' : 0 < cosh t := cosh_pos t
  have hh : √((4 * cosh t ^ 2 - x^2) * (tanh t)^2) = |v| := height_of_G x v
  rw [← hh]
  apply le_sqrt_of_sq_le
  rw [tanh_eq_sinh_div_cosh,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he : C^2 * cosh t ^ 2 ≤ 4*cosh t ^ 2 - x^2 := by
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (cosh t)),
      mul_le_mul_of_nonneg_left (show 1 ≤ cosh t^2 by nlinarith) (sq_nonneg x)]
  have ht : t^2 ≤ sinh t ^ 2 := by
    have hu : 0 ≤ t := G_nonneg x v
    nlinarith [self_le_sinh_iff.mpr hu]
  rw [mul_pow,mul_assoc,mul_comm (t^2)]
  exact mul_le_mul he ht (sq_nonneg _) ((by positivity : 0 ≤ C^2*cosh t^2).trans he)

lemma chord_aux (hc : Continuous w) (hm : ∀ z ∈ Ioo a u, ∀ δ > (0:ℝ),
    ∃ s ∈ Ioo 0 δ, π*w z ≤ projectedAvg w z s)
    (hx : x ∈ Icc a u) {c : ℝ} (h1 : w a ≤ c + d*a) (h2 : w u ≤ c+d*u) :
    w x ≤ c + d*x := by
  by_contra! h'
  have hx1 : a < x := lt_of_le_of_ne hx.1 (by rintro rfl;linarith)
  have hx2 : x < u := lt_of_le_of_ne hx.2 (by rintro rfl;linarith)
  obtain ⟨e,he,he'⟩ := exists_between (div_pos (sub_pos.mpr h')
    (mul_pos (sub_pos.mpr hx1) (sub_pos.mpr hx2)))
  rw [lt_div_iff₀ (by nlinarith : 0 < (x-a)*(u-x))] at he'
  let H (z : ℝ) := w z - (c+d*z) - e*((z-a)*(u-z))
  obtain ⟨z,hz,hz'⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩
    (show Continuous H by unfold H;fun_prop).continuousOn
  have hh : 0 < H z := (show 0 < H x by unfold H;linarith).trans_le (hz' hx)
  have hz1 : a < z := lt_of_le_of_ne hz.1 (by rintro rfl; unfold H at hh; nlinarith)
  have hz2 : z < u := lt_of_le_of_ne hz.2 (by rintro rfl; unfold H at hh; nlinarith)
  obtain ⟨s,⟨hs,hb⟩,hl⟩ := hm z ⟨hz1,hz2⟩ _ (lt_min (sub_pos.mpr hz1) (sub_pos.mpr hz2))
  have hs1 := (lt_min_iff.mp hb).1
  have hs2 := (lt_min_iff.mp hb).2
  have hu := projected_quad hc z s (w z) ((d+e*(a+u-2*z))*s) (-e*s^2) (by
    intro t ht
    have hh := abs_le.mp ht
    have hv : z+s*t ∈ Icc a u :=
      ⟨by nlinarith [hh.1],by nlinarith [hh.2]⟩
    have he := hz' hv
    change H (z+s*t) ≤ H z at he
    unfold H at he
    linarith)
  linarith [mul_pos (mul_pos pi_pos he) (sq_pos_of_pos hs)]


lemma convex_from_projected (hc : Continuous w) (hm : ∀ z ∈ Ioo a u, ∀ δ > (0:ℝ),
    ∃ s ∈ Ioo 0 δ, π*w z ≤ projectedAvg w z s) :
    ConvexOn ℝ (Icc a u) w := by
  refine convexOn_of_slope_mono_adjacent (convex_Icc a u) ?_
  intro x y z hx hz hxy hyz
  let d := (w z-w x)/(z-x)
  have he : d*(z-x) = w z - w x := div_mul_cancel₀ _ (by linarith)
  have hh : w y ≤ (w x-d*x) + d*y := chord_aux hc (d:=d) (a:=x) (u:=z)
    (fun t ht => hm t ⟨hx.1.trans_lt ht.1,ht.2.trans_le hz.2⟩) ⟨hxy.le,hyz.le⟩
      (by linarith) (by linarith)
  apply le_trans (b:=d)
  · rw [div_le_iff₀ (by linarith : 0 < y-x)];linarith
  · rw [le_div_iff₀ (by linarith : 0 < z-y)];linarith

lemma Balanced.semi (h : Balanced q r) {C : ℝ} (hC : 0 < C)
    (hB : ∀ x ∈ Icc a u, x^2+C^2 ≤ 4) (p : ℝ) :
    ConvexOn ℝ (Icc a u) (fun x => W (profile q r) x + (8/C)*(x-p)^2) := by
  let w := W (profile q r)
  have hc : Continuous w := h.W_cont
  apply convex_from_projected (hc.add (by fun_prop))
  intro x hx δ hδ
  obtain ⟨s,hs,hb⟩ := exists_between (lt_min hδ (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)))
  obtain ⟨hsδ,hs1,hs2⟩ := show s < δ ∧ s < x-a ∧ s < u-x by simpa [lt_min_iff] using hb
  refine ⟨s,⟨hs,hsδ⟩,?_⟩
  have hh : π*w x - 2*π*s*(2*s/C) ≤ projectedAvg w x s := by
    apply h.dev_bound hs
    intro v θ hv
    have hw : x+s*cos θ ∈ Icc a u :=
      ⟨by nlinarith [neg_one_le_cos θ],by nlinarith [cos_le_one θ]⟩
    rw [le_div_iff₀ hC]
    refine (G_near (hB _ hw)).trans ((abs_add_le _ _).trans ?_)
    rw [abs_mul,abs_of_pos hs]; nlinarith [abs_sin_le_one θ]
  let K := 8/C
  have he (θ : ℝ) : K*(x+s*cos θ-p)^2 =
      K*(x-p)^2 + (2*K*(x-p)*s)*cos θ + (K*s^2)*(cos θ)^2 := by ring
  have hq : (∫ θ in (0:ℝ)..π, K*(x+s*cos θ-p)^2) = π*K*(x-p)^2 + π*K*s^2/2 := by
    simp_rw [he]
    rw [intervalIntegral.integral_add,intervalIntegral.integral_add,
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,integral_cos,integral_cos_sq]
    · simp [smul_eq_mul];ring
    all_goals apply Continuous.intervalIntegrable;fun_prop
  change π*(w x + K*(x-p)^2) ≤ ∫ θ in (0:ℝ)..π, w (x+s*cos θ) + K*(x+s*cos θ-p)^2
  rw [intervalIntegral.integral_add,hq]
  · have hq' : π*K*s^2/2 = 2*π*s*(2*s/C) := by unfold K;ring
    unfold projectedAvg at hh
    linarith
  all_goals apply Continuous.intervalIntegrable;fun_prop

theorem Balanced.quadratic (h : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) :
    ∃ B > (0:ℝ), ∀ᶠ x in 𝓝 p, |deficit (profile q r) p x| ≤ B * (x-p)^2 ∧
      |deriv (deficit (profile q r) p) x| ≤ B * |x-p| := by
  let R := (|p|+2)/2
  have ht : |p| < 2 := abs_lt.mpr ⟨hp,hp'⟩
  have hR : |p| < R := by unfold R;linarith
  have hR' : R < 2 := by unfold R;linarith
  have hR0 : 0 < R := (abs_nonneg _).trans_lt hR
  let C := √(4-R^2)
  have hc : 0 < 4-R^2 := by nlinarith
  have hC : 0 < C := sqrt_pos.mpr hc
  let K := 8/C
  have hK : 0 < K := by unfold K; positivity
  let W₀ := W (profile q r)
  let d := deficit (profile q r) p
  let f (z : ℝ) := W₀ z + K*(z-p)^2
  have hm (t : ℝ) : W₀ t ≤ W₀ p := hs.maximum t
  have hv : ConvexOn ℝ (Icc (-R) R) f := h.semi hC (by
    intro x hx
    unfold C
    rw [sq_sqrt hc.le]
    linarith [sq_le_sq.mpr ((abs_le.mpr hx).trans (le_abs_self R))]) p
  refine ⟨7*K,by positivity,?_⟩
  have he : 0 < (R-|p|)/2 := by linarith
  filter_upwards [Metric.ball_mem_nhds p he] with x hx
  rw [mem_ball,Real.dist_eq] at hx
  let t := |x-p|
  have h1 := (abs_le.mp (le_refl t)).1
  have h2 := (abs_le.mp (le_refl t)).2
  have h3 := abs_le.mp (le_refl |p|)
  have ht : 0 ≤ t := abs_nonneg _
  change t < _ at hx
  have hx1 : x ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have hx2 : 2*p-x ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have hx3 : x-t ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have hx4 : x+t ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have h4 : t^2 = (x-p)^2 := sq_abs _
  have h5 : 2*W₀ p ≤ f x + f (2*p-x) := by
    have hh := hv.2 hx1 hx2 (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul,show (1:ℝ)/2*x+1/2*(2*p-x)=p by ring] at hh
    have hfp : f p = W₀ p := by simp [f]
    rw [hfp] at hh
    linarith
  have h6 : W₀ p - K*t^2 ≤ f x := by
    rw [h4]
    unfold f at h5 ⊢
    linarith [hm (2*p-x)]
  constructor
  · have hh : 0 ≤ d x := sub_nonneg.mpr (hm x)
    change |d x| ≤ _
    rw [abs_of_nonneg hh]
    change W₀ p-W₀ x ≤ _
    rw [h4] at h6
    unfold f at h6
    linarith [mul_nonneg hK.le (sq_nonneg (x-p))]
  change |deriv d x| ≤ 7*K*t
  by_cases hz : x=p
  · subst x
    have hmin : IsLocalMin d p := by
      filter_upwards with z
      show W₀ p - W₀ p ≤ W₀ p - W₀ z
      linarith [hm z]
    rw [hmin.deriv_eq_zero,abs_zero]
    positivity
  have ht' : 0 < t := abs_pos.mpr (sub_ne_zero.mpr hz)
  by_cases hf : DifferentiableAt ℝ d x
  · have hw : HasDerivAt W₀ (-(deriv d x)) x := by
      simpa [d,deficit,W₀] using hf.hasDerivAt.const_sub (W₀ p)
    have fd : HasDerivAt f (-deriv d x + K*(2*(x-p))) x := by
      simpa [f] using! hw.add ((((hasDerivAt_id' x).sub_const p).pow 2).const_mul K)
    have h7 := hv.le_slope_of_hasDerivAt hx1 hx4 (by linarith) fd
    have h8 := hv.slope_le_of_hasDerivAt hx3 hx1 (by linarith) fd
    rw [slope_def_field,le_div_iff₀ (by linarith : 0 < x+t-x)] at h7
    rw [slope_def_field,div_le_iff₀ (by linarith : 0 < x-(x-t))] at h8
    have h9 (z : ℝ) (hz : |z-p| ≤ 2*t) : f z ≤ W₀ p + 4*K*t^2 := by
      have hh := sq_le_sq.mpr (hz.trans (le_abs_self _))
      unfold f
      linarith [hm z,mul_le_mul_of_nonneg_left hh hK.le]
    have ha := h9 (x+t) (abs_le.mpr ⟨by linarith,by linarith⟩)
    have hb := h9 (x-t) (abs_le.mpr ⟨by linarith,by linarith⟩)
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_right _ ht'
      linarith [mul_le_mul_of_nonneg_left h1 (mul_pos hK ht').le]
    · apply le_of_mul_le_mul_right _ ht'
      linarith [mul_le_mul_of_nonneg_left h2 (mul_pos hK ht').le]
  · rw [deriv_zero_of_not_differentiableAt hf,abs_zero]; positivity

#print axioms Balanced.quadratic
end Split509
