import RegIntegral
/-!
The quotient U(x,0)/b(x) has a smooth extension through the common endpoint −2.
Use the compact integral for arsinh(√a)/√a rather than dividing Puiseux series.
-/
open Set Real Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace Split509
variable {p x s a : ℝ}

def arcNorm (a : ℝ) := ∫ t in Icc (0:ℝ) 1, (√(1+a*t^2))⁻¹

lemma arcNorm_smooth (ha : 0 ≤ a) : ContDiffAt ℝ ∞ arcNorm a := by
  refine Chart.integral_smooth (f := fun z : ℝ × ℝ => (√(1+z.1*z.2^2))⁻¹) isCompact_Icc ?_
  intro t _
  fun_prop (disch := dsimp; positivity)

lemma arcNorm_running {u : ℝ} (hu : 0 ≤ u) : sinh u * arcNorm ((sinh u)^2) = u := by
  let f := fun t => log (sinh u*t + √(1+(sinh u)^2*t^2))
  let f' := fun t => sinh u * (√(1+(sinh u)^2*t^2))⁻¹
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hu' := sinh_nonneg_iff.mpr hu
    have ht' := ht.1
    have hs : 0 < 1+(sinh u)^2*t^2 := by positivity
    have hf := ((hasDerivAt_id' t).const_mul (sinh u)).add
      (((((hasDerivAt_id' t).pow 2).const_mul ((sinh u)^2)).const_add 1).sqrt hs.ne')
    have hne : 0 < sinh u*t + √(1+(sinh u)^2*t^2) := by positivity
    convert! hf.log hne.ne' using 1
    dsimp [f']
    have hr := Real.sqrt_pos.mpr hs
    field_simp
    ring
  have hi : IntervalIntegrable f' volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold f'
    fun_prop (disch := intro; positivity)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [arcNorm,integral_Icc_eq_integral_Ioc,← integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one,he]
  simp [f, ← cosh_sq',Real.sqrt_sq (cosh_pos u).le,sinh_add_cosh]

lemma arcNorm_ne (ha : 0 ≤ a) : arcNorm a ≠ 0 := by
  let t := arcosh (1+2*a)
  have ht := arcosh_nonneg (show 1 ≤ 1+2*a by linarith)
  have he : sinh (t/2)^2 = a := by
    have hu := cosh_two_mul (t/2)
    rw [show 2*(t/2) = t by ring,cosh_sq] at hu
    linarith [show cosh t = 1+2*a from cosh_arcosh (by linarith)]
  have hu := arcNorm_running (u := t/2) (by linarith)
  rw [he] at hu
  intro h
  rw [h,mul_zero] at hu
  rw [← hu] at he
  rw [← he] at h
  norm_num [arcNorm] at h

def leftParam (x : ℝ) := -(x+2)/4
def leftSlope (p x : ℝ) :=
  √(4/(p+2)) * arcNorm ((4/(p+2))*leftParam x) / arcNorm (leftParam x)

lemma leftSlope_smooth (hp : -2 < p) (hx : x ≤ -2) : ContDiffAt ℝ ∞ (leftSlope p) x := by
  have ha : 0 ≤ leftParam x := by unfold leftParam; linarith
  have hk : 0 < 4/(p+2) := div_pos (by norm_num) (by linarith)
  have ht : ContDiffAt ℝ ∞ leftParam x := by unfold leftParam; fun_prop
  exact ContDiffAt.div (contDiffAt_const.mul
    ((arcNorm_smooth (mul_nonneg hk.le ha)).fun_comp x (f := fun u => 4/(p+2) * leftParam u) (contDiffAt_const.mul ht)))
    ((arcNorm_smooth ha).fun_comp x (f := leftParam) ht) (arcNorm_ne ha)

lemma sinh_half_sq (u : ℝ) : sinh (u/2)^2 = (cosh u-1)/2 := by
  have hu := cosh_two_mul (u/2)
  rw [show 2*(u/2) = u by ring,cosh_sq] at hu
  linarith

lemma b_left (hx : x ≤ -2) : b x = arcosh (-x/2) := by
  rw [b,G,slitGreen,major_formula,xy_zero,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (by linarith : x - -2 ≤ 0),abs_of_nonpos (by linarith : x-2 ≤ 0)]
  congr 1;ring

lemma U_left (hp : -2 < p) (hx : x ≤ -2) :
    U p x 0 = arcosh (1+2*((4/(p+2))*leftParam x)) := by
  rw [U,xy_zero,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonpos (by linarith : x - -2 ≤ 0),abs_of_nonpos (by linarith : x-p ≤ 0)]
  have he : 0 < p+2 := by linarith
  congr 1;unfold leftParam;field_simp;ring

lemma U_slope (hp : -2 < p) (hx : x ≤ -2) : U p x 0 = b x * leftSlope p x := by
  let k := 4/(p+2)
  have hk : 0 < k := div_pos (by norm_num) (by linarith)
  have ht : 0 ≤ leftParam x := by unfold leftParam; linarith
  have hu : 0 ≤ U p x 0 / 2 := by
    rw [U_left hp hx]
    exact div_nonneg (arcosh_nonneg (by linarith [mul_nonneg hk.le ht])) (by norm_num)
  have hb : 0 ≤ b x / 2 := div_nonneg (G_nonneg x 0) (by norm_num)
  have h₁ : sinh (U p x 0 /2)^2 = k * leftParam x := by
    rw [sinh_half_sq,U_left hp hx,cosh_arcosh (by linarith [mul_nonneg hk.le ht])]
    unfold k;ring
  have h₂ : sinh (b x /2)^2 = leftParam x := by
    rw [sinh_half_sq,b_left hx,cosh_arcosh (by linarith),leftParam]
    ring
  have h₃ : sinh (U p x 0 /2) = √k * sinh (b x /2) := by
    rw [← sq_eq_sq₀ (sinh_nonneg_iff.mpr hu)
      (mul_nonneg (sqrt_nonneg _) (sinh_nonneg_iff.mpr hb)), mul_pow, h₁,h₂,sq_sqrt hk.le]
  have h₄ := arcNorm_running hu
  have h₅ := arcNorm_running hb
  rw [h₁,h₃] at h₄
  rw [h₂] at h₅
  have hn := arcNorm_ne ht
  change U p x 0 = b x * (√k * arcNorm (k*leftParam x) / arcNorm (leftParam x))
  rw [← mul_div_assoc, eq_div_iff hn]
  linear_combination -2 * arcNorm (leftParam x) * h₄ + 2 * √k * arcNorm (k*leftParam x) * h₅

lemma F_left (hp : -2 < p) (hx : x ≤ -2) (hs : 0 ≤ s) (hu : s ≤ b x) :
    F p x s = s * leftSlope p x := by
  rcases eq_or_lt_of_le hu with h|h
  · rw [h, show b x = G x 0 from rfl, transplant_slit,U_slope hp hx];rfl
  have hb : 0 < b x := hs.trans_lt h
  have ht : x < -2 := lt_of_le_of_ne hx (by
    rintro rfl
    have hh := b_left le_rfl
    norm_num at hh
    exact hb.ne' hh)
  rw [F,if_neg (not_le.mpr h),if_pos ht,U_slope hp hx]
  field_simp

lemma U_right (hp' : p < 2) (hx : 2 ≤ x) :
    U p x 0 = arcosh ((2*x+2-p)/(p+2)) := by
  rw [U,xy_zero,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ x - -2),abs_of_nonneg (by linarith : 0 ≤ x-p)]
  congr 1;ring

lemma F_right (hp' : p < 2) (hx : 2 ≤ x) (hu : s ≤ b x) :
    F p x s = arcosh ((2*x+2-p)/(p+2)) := by
  rw [← U_right hp' hx]
  rcases eq_or_lt_of_le hu with h|h
  · rw [h,b,transplant_slit]
  rw [F,if_neg (not_le.mpr h),if_neg (by linarith : ¬ x < -2)]

theorem F_lower_extension (hp : -2 < p) (hp' : p < 2) (hx : 2 ≤ |x|) (s : ℝ) :
    ∃ f : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ f (x,s) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (x,s), 2 ≤ |z.1| → 0 ≤ z.2 → z.2 ≤ b z.1 → F p z.1 z.2 = f z := by
  rcases le_abs'.mp hx with h|h
  · refine ⟨fun z => z.2 * leftSlope p z.1,contDiffAt_snd.mul
      ((leftSlope_smooth hp h).fun_comp (x,s) (f := Prod.fst) contDiffAt_fst),?_⟩
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds (show x < 2 by linarith))]
      with z hz hx' hs hu
    exact F_left hp ((le_abs'.mp hx').resolve_right (not_le.mpr hz)) hs hu
  · have hh : 1 < (2*x+2-p)/(p+2) := (lt_div_iff₀ (by linarith : 0 < p+2)).mpr (by linarith)
    refine ⟨fun z => arcosh ((2*z.1+2-p)/(p+2)),(contDiffAt_arcosh hh).fun_comp
      (x,s) (f := fun z : ℝ × ℝ => (2*z.1+2-p)/(p+2)) (by fun_prop),?_⟩
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds (show -2 < x by linarith))]
      with z hz hx' _ hu
    exact F_right hp' ((le_abs'.mp hx').resolve_left (not_le.mpr hz)) hu

#print axioms F_lower_extension
#print axioms U_slope
end Split509
