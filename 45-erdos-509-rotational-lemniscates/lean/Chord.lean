import Projected
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

lemma projected_quad (hw : Continuous w) (x s c d f : ℝ)
    (ht : ∀ t : ℝ, |t| ≤ 1 → w (x+s*t) ≤ c + d*t + f*t^2) :
    projectedAvg w x s ≤ π*c + π*f/2 := by
  let v (θ : ℝ) := c + d*cos θ + f*(cos θ)^2
  have h : (∫ θ in (0:ℝ)..π, v θ) = π*c + π*f/2 := by
    unfold v
    rw [intervalIntegral.integral_add,intervalIntegral.integral_add,
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,integral_cos,integral_cos_sq]
    · simp [smul_eq_mul];ring
    all_goals apply Continuous.intervalIntegrable;fun_prop
  rw [← h]
  apply intervalIntegral.integral_mono_on pi_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold v;fun_prop) _ _)
  exact fun θ _ => ht _ (abs_cos_le_one θ)

lemma Balanced.outer_chord (h : Balanced q r) (ha : 2 ≤ a)
    (hx : x ∈ Icc a u) {c : ℝ}
    (h1 : W (profile q r) a ≤ c + d*a) (h2 : W (profile q r) u ≤ c+d*u) :
    W (profile q r) x ≤ c + d*x := by
  let w := W (profile q r)
  have hc : Continuous w := h.W_cont
  by_contra! h'
  change c+d*x < w x at h'
  change w a ≤ _ at h1
  change w u ≤ _ at h2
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
  obtain ⟨s,hs,hb⟩ := exists_between (lt_min (sub_pos.mpr hz1) (sub_pos.mpr hz2))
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
  have hl : π*w z ≤ projectedAvg w z s := h.outer_subavg hs (by linarith)
  linarith [mul_pos (mul_pos pi_pos he) (sq_pos_of_pos hs)]

lemma Balanced.outer_nonneg (h : Balanced q r) (hx : 2 ≤ x) : 0 ≤ W (profile q r) x := by
  let w := W (profile q r)
  have hh : Tendsto w atTop (𝓝 0) := h.W_zero.mono_left IsOrderBornology.atTop_le_cobounded
  by_contra! hx'
  change w x < 0 at hx'
  obtain ⟨z,hz,hz'⟩ := ((hh.eventually (lt_mem_nhds (show w x/2 < 0 by linarith))).and
    (eventually_gt_atTop x)).exists
  obtain ⟨u,hu,hu'⟩ := ((hh.eventually (gt_mem_nhds (show 0 < -w x/2 by linarith))).and
    (eventually_gt_atTop (4*z-3*x))).exists
  let d := (-w x)/(2*(z-x))
  have hd : 0 < d := div_pos (by linarith) (by linarith)
  have he : d*(2*(z-x)) = -w x := div_mul_cancel₀ _ (by linarith)
  have hc : w z ≤ (w x-d*x) + d*z :=
    h.outer_chord (u:=u) (d:=d) (c:=w x-d*x) hx ⟨hz'.le,by linarith⟩ (by change w x ≤ _;linarith)
      (by change w u ≤ _; nlinarith [mul_lt_mul_of_pos_left hu' hd])
  linarith

theorem Balanced.W_positive (h : Balanced q r) {z : ℂ} (hz : z ∈ body q r) (hx : 2 < z.re) :
    ∃ x, 0 < W (profile q r) x := by
  obtain ⟨u,hu,hmax⟩ := (body_compact h.degree r).exists_isMaxOn ⟨z,hz⟩ Complex.continuous_re.continuousOn
  have hU : 2 < u.re := hx.trans_le (hmax hz)
  obtain ⟨s,hs,hs'⟩ := exists_between (sub_pos.mpr hU)
  have ht := h.boundary_strict (v:=u.im) hs (by linarith : s+2 < u.re)
    (by simpa [xy] using hu) (by
      intro hh
      have hh' : (xy (u.re+s) u.im).re ≤ u.re := hmax hh
      rw [xy_re] at hh'
      linarith)
  by_contra! h'
  have hl := projected_quad h.W_cont u.re s 0 0 0 (fun t _ => by simpa using h' (u.re+s*t))
  linarith [mul_nonneg pi_pos.le (h.outer_nonneg hU.le)]

#print axioms Balanced.W_positive
end Split509
