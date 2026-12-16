import Slit

open Set Real
noncomputable section
namespace Split509

def xy (x y : ℝ) : ℂ := x + y*Complex.I
def G (x y : ℝ) : ℝ := slitGreen (xy x y)
def b (x : ℝ) := G x 0
def ratio (p : ℝ) := (p+2)/4
def midpoint (p : ℝ) := (p-2)/2

@[simp] lemma xy_re (x y : ℝ) : (xy x y).re = x := by simp [xy]
@[simp] lemma xy_im (x y : ℝ) : (xy x y).im = y := by simp [xy]
@[simp] lemma xy_zero (x : ℝ) : xy x 0 = x := by simp [xy]

theorem G_nonneg (x y : ℝ) : 0 ≤ G x y := slit_nonneg _

lemma xy_dist (x y a : ℝ) :
    ‖xy x y - (a : ℂ)‖^2 = (x-a)^2 + y^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; simp [pow_two]

lemma major_formula (x y : ℝ) :
    major (xy x y) = (‖xy x y - ((-2:ℝ):ℂ)‖ + ‖xy x y - ((2:ℝ):ℂ)‖)/4 := by
  simp [major,sub_neg_eq_add]

lemma vertical_mono {y v : ℝ} (h : |y| ≤ |v|) (x : ℝ) : G x y ≤ G x v := by
  have hh (a : ℝ) : ‖xy x y - (a : ℂ)‖ ≤ ‖xy x v - (a : ℂ)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [xy_dist,xy_dist]
    exact add_le_add le_rfl (sq_le_sq.mpr h)
  apply (Real.arcosh_le_arcosh (zero_lt_one.trans_le (major_ge _))
    (zero_lt_one.trans_le (major_ge _))).mpr
  rw [major_formula,major_formula]
  exact div_le_div_of_nonneg_right (add_le_add (hh _) (hh _)) (by norm_num)

/-- Height of the confocal ellipse, expressed as the square root of
    (4 cosh² s - x²) tanh² s. -/
def height (x s : ℝ) := √((4 * Real.cosh s ^ 2 - x^2) * (Real.tanh s)^2)

lemma height_of_G (x y : ℝ) : height x (G x y) = |y| := by
  let c := Real.cosh (G x y)
  let u := ‖xy x y - ((-2:ℝ):ℂ)‖
  let v := ‖xy x y - ((2:ℝ):ℂ)‖
  have hc : 0 < c := Real.cosh_pos _
  have hs : u + v = 4*c := by
    unfold c G slitGreen
    rw [Real.cosh_arcosh (major_ge _),major_formula]
    unfold u v
    ring
  have hu : u^2 = (x- -2)^2+y^2 := xy_dist x y (-2)
  have hv : v^2 = (x-2)^2+y^2 := xy_dist x y 2
  have hd : (u-v)*c = 2*x := by
    linear_combination (hu - hv - (u-v)*hs)/4
  have hsum : (u-v)^2 = 4*x^2 + 4*y^2 + 16 - 16*c^2 := by
    linear_combination 2*hu + 2*hv - (u+v+4*c)*hs
  have he : (4*c^2-x^2)*((c^2-1)/c^2) = y^2 := by
    field_simp
    linear_combination (c^2*hsum - ((u-v)*c+2*x)*hd)/4
  unfold height
  rw [Real.tanh_eq_sinh_div_cosh,div_pow,
    show Real.sinh (G x y)^2 = c^2-1 by unfold c; rw [Real.cosh_sq]; ring,
    he, Real.sqrt_sq_eq_abs]

def U (p x y : ℝ) :=
  Real.arcosh ((‖xy x y - ((-2:ℝ):ℂ)‖ + ‖xy x y - (p:ℂ)‖)/(p+2))

theorem U_is_slit {p : ℝ} (hp : -2 < p) (x y : ℝ) :
    U p x y = slitGreen ((xy x y - (midpoint p : ℂ))/(ratio p : ℂ)) := by
  have ha : 0 < ratio p := by unfold ratio; linarith
  have hne : (ratio p : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have he : (midpoint p : ℂ) - 2*ratio p = ((-2:ℝ) : ℂ) := by
    unfold midpoint ratio; push_cast; ring
  have hf : (midpoint p : ℂ) + 2*ratio p = p := by
    unfold midpoint ratio; push_cast; ring
  let z := xy x y
  have h1 : (z - (midpoint p : ℂ))/(ratio p : ℂ) + 2 =
      (z-((-2:ℝ):ℂ))/(ratio p : ℂ) := by rw [← he]; field_simp; ring
  have h2 : (z - (midpoint p : ℂ))/(ratio p : ℂ) - 2 =
      (z-(p:ℂ))/(ratio p : ℂ) := by
    conv_rhs => rw [← hf]
    field_simp
    ring
  unfold U slitGreen major
  rw [h1,h2,norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  congr 1
  unfold z ratio
  have hh : 0 < p+2 := by linarith
  field_simp

def F (p x s : ℝ) :=
  if b x ≤ s then U p x (height x s)
  else if x < -2 then s * U p x 0 / b x else U p x 0

theorem transplant_slit (p x y : ℝ) : F p x (G x y) = U p x y := by
  have hb : b x ≤ G x y := vertical_mono (by simp) x
  have hn (a : ℝ) : ‖xy x |y| - (a : ℂ)‖ = ‖xy x y - (a : ℂ)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),xy_dist,xy_dist,sq_abs]
  rw [F,if_pos hb,height_of_G,U,U,hn,hn]

theorem transplant_zero {p x : ℝ} (hp : -2 < p) (hx : x ≤ p) : F p x 0 = 0 := by
  by_cases h : x < -2
  · have hn : b x ≠ 0 := by
      intro he
      have hh := ((slit_zero _).mp he).2
      rw [xy_re,abs_le] at hh
      linarith
    have hg : 0 < b x := lt_of_le_of_ne (G_nonneg x 0) hn.symm
    rw [F,if_neg (not_le.mpr hg),if_pos h]
    simp
  have hu : U p x 0 = 0 := by
    have hne : p+2 ≠ 0 := by linarith
    unfold U
    rw [xy_zero,← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x - -2),
        abs_of_nonpos (by linarith : x-p ≤ 0),show x - -2 + -(x-p) = p+2 by ring,
        div_self hne,Real.arcosh_zero]
  have he : height x 0 = 0 := by simp [height]
  simp [F,he,hu]

lemma trial_zero {q : Polynomial ℂ} {r p x y : ℝ} (hp : -2 < p) (hx : x ≤ p)
    (hz : xy x y ∈ body q r) : F p x (green q r (xy x y)) = 0 := by
  rw [green_zero hz,transplant_zero hp hx]

end Split509
