import RegFlux
/-!
Rectify both confocal seams by (u,s) ↦ (2u cosh s,s). The x-component
of the ordinary divergence transforms into minus the normal flux. Unlike
b'(x), this speed remains bounded at both endpoints.
-/
open Set Real Filter Topology MeasureTheory Metric
open scoped ContDiff
noncomputable section
namespace Split509.Chart
open Weak
variable {p x s u : ℝ} {f g φ : Test} {z : ℝ × ℝ}

def width (s : ℝ) := 2 * cosh s
def grid (z : ℝ × ℝ) : ℝ × ℝ := (z.1 * width z.2,z.2)

lemma width_pos (s : ℝ) : 0 < width s := mul_pos (by norm_num) (cosh_pos _)
lemma width_deriv (s : ℝ) : HasDerivAt width (2*sinh s) s :=
  (hasDerivAt_cosh s).const_mul 2

lemma grid_speed (u s : ℝ) : speed (grid (u,s)) = u * (2*sinh s) := by
  dsimp [speed,grid,width]
  have h := cosh_pos s
  field_simp

lemma grid_smooth : ContDiff ℝ ⊤ grid := by unfold grid width;fun_prop

lemma grid_upper (hu : |u| ≤ 1) (hs : 0 ≤ s) : b (u * width s) ≤ s := by
  have he : |u * width s| ≤ 2*cosh s := by
    rw [abs_mul,abs_of_pos (width_pos _)]
    exact mul_le_of_le_one_left (width_pos _).le hu
  by_cases h : |u * width s| ≤ 2
  · have hb : b (u * width s) = 0 := (slit_zero _).mpr (by simp only [slit,mem_ofPred_eq,xy_im,xy_re,true_and];exact h)
    exact hb ▸ hs
  have hb : cosh (b (u * width s)) = |u * width s|/2 := by
    rcases lt_abs.mp (not_le.mp h) with h'|h'
    · rw [b_right h'.le,abs_of_pos (by linarith : 0 < u*width s),cosh_arcosh (by linarith)]
    · rw [b_left (by linarith : u*width s ≤ -2),abs_of_neg (by linarith : u*width s < 0),
        cosh_arcosh (by linarith)]
  have hh := cosh_le_cosh.mp (by rw [hb];linarith : cosh (b (u * width s)) ≤ cosh s)
  rwa [abs_of_nonneg (show 0 ≤ b _ from G_nonneg _ 0),abs_of_nonneg hs] at hh

lemma grid_outer (hu : 1 ≤ |u|) : 2 ≤ |u*width s| := by
  rw [abs_mul,abs_of_pos (width_pos _)]
  exact le_trans (show 2 ≤ width s by unfold width;linarith [one_le_cosh s])
    (le_mul_of_one_le_left (width_pos _).le hu)

lemma grid_edge (hu : |u| = 1) (hs : 0 ≤ s) : b (u*width s) = s := by
  refine le_antisymm (grid_upper hu.le hs) ?_
  have h := upper_abscissa (x := u*width s) le_rfl
  rw [abs_mul,hu,one_mul,abs_of_pos (width_pos _),width] at h
  have hh := cosh_le_cosh.mp (by unfold width;linarith : cosh s ≤ cosh (b (u*width s)))
  rwa [abs_of_nonneg (show 0 ≤ b _ from G_nonneg _ 0),abs_of_nonneg hs] at hh

lemma grid_lower (hu : 1 < |u|) (s : ℝ) : s < b (u*width s) := by
  by_contra! h
  have he := upper_abscissa h
  rw [abs_mul,abs_of_pos (width_pos _)] at he
  exact not_lt.mpr he (lt_mul_of_one_lt_left (width_pos _) hu)

lemma grid_curve (u s : ℝ) :
    HasDerivAt (fun t => grid (u,t)) (speed (grid (u,s)),1) s := by
  rw [grid_speed]
  exact ((width_deriv s).const_mul u).prodMk (hasDerivAt_id' s)

lemma grid_move (hf : DifferentiableAt ℝ f (grid (u,s))) :
    HasDerivAt (fun t => f (grid (u,t))) (moving f (grid (u,s))) s := by
  have hd := hf.hasFDerivAt.comp_hasDerivAt s (f := fun t => grid (u,t)) (grid_curve u s)
  rw [show ((speed (grid (u,s)),1) : ℝ × ℝ) = (0,1) + speed (grid (u,s)) • ((1,0) : ℝ × ℝ)
    by ext <;> simp,map_add,map_smul] at hd
  exact hd

lemma grid_accel (u s : ℝ) :
    ds speed (grid (u,s)) + speed (grid (u,s)) * dx speed (grid (u,s)) = u * width s := by
  have he : (fun t => speed (grid (u,t))) = fun t => u * (2*sinh t) := funext (grid_speed u)
  have h := grid_move ((speed_smooth (grid (u,s))).differentiableAt (by simp))
  rw [he] at h
  exact h.unique (((hasDerivAt_sinh s).const_mul 2).const_mul u)

lemma grid_second (hf : ContDiffAt ℝ 2 f (grid (u,s))) :
    HasDerivAt (fun t => moving f (grid (u,t)))
      (movingH f (grid (u,s)) + (u * width s) * dx f (grid (u,s))) s := by
  have ha := grid_move ((dx_one hf).differentiableAt one_ne_zero)
  have hu := grid_move ((ds_one hf).differentiableAt one_ne_zero)
  have hs := grid_move ((speed_smooth (grid (u,s))).differentiableAt (by simp))
  convert! hu.add (hs.fun_mul ha) using 1
  unfold moving movingH
  rw [← mixed hf, grid_accel]
  ring

lemma grid_high_H (hp : -2 < p) (hp' : p < 2) (hu : |u| = 1) (hs : 0 < s) :
    movingH (high p) (grid (u,s)) = 0 := by
  have hx : 2 < |u * width s| := by
    rw [abs_mul,hu,one_mul,abs_of_pos (width_pos _),width]
    linarith [one_lt_cosh.mpr hs.ne']
  have hb : deriv b (u * width s) * speed (grid (u,s)) = 1 := by
    have he : b ∘ (fun t => u*width t) =ᶠ[𝓝 s] id := by
      filter_upwards [lt_mem_nhds hs] with t ht
      exact grid_edge hu ht.le
    have h := ((b_smooth hx).differentiableAt (by simp)).hasDerivAt.comp s
      (h := fun t => u * width t) ((width_deriv s).const_mul u)
    rw [grid_speed]
    exact h.unique ((hasDerivAt_id s).congr_of_eventuallyEq he)
  have he := crease_high hp hp' hx
  unfold th at he
  rw [grid_edge hu hs.le] at he
  let a := dx (dx (high p)) (grid (u,s))
  let v := dx (ds (high p)) (grid (u,s))
  let d := ds (ds (high p)) (grid (u,s))
  let D := deriv b (u*width s)
  let C := speed (grid (u,s))
  change a + 2 * D * v + D^2 * d = 0 at he
  change D * C = 1 at hb
  change d + 2 * C * v + C^2 * a = 0
  linear_combination C^2*he - (2*C*v + (D*C+1)*d)*hb

lemma grid_jets (hp : -2 < p) (hp' : p < 2) (hu : |u| = 1) (hs : 0 < s) :
    moving (high p) (grid (u,s)) = moving (low p) (grid (u,s)) ∧
      (u * width s) * dx (high p) (grid (u,s)) =
        movingH (low p) (grid (u,s)) + (u * width s) * dx (low p) (grid (u,s)) := by
  have he : (fun t => high p (grid (u,t))) =ᶠ[𝓝 s] fun t => low p (grid (u,t)) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    have h := low_trace hp hp' (grid_outer (s := t) hu.ge)
    rw [grid_edge hu ht.le] at h
    exact h
  have hh (t : ℝ) (ht : 0 < t) : ContDiffAt ℝ 2 (high p) (grid (u,t)) :=
    (high_smooth hp hp' (grid_upper hu.le ht.le) (.inr ht.ne')).of_le le_top
  have hl (t : ℝ) : ContDiffAt ℝ 2 (low p) (grid (u,t)) :=
    (low_smooth hp hp' (grid_outer hu.ge) t).of_le
      (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have hd : (fun t => moving (high p) (grid (u,t))) =ᶠ[𝓝 s] fun t => moving (low p) (grid (u,t)) := by
    filter_upwards [lt_mem_nhds hs,he.deriv] with t ht ht'
    rw [← (grid_move ((hh t ht).differentiableAt (by norm_num))).deriv,ht',
      (grid_move ((hl t).differentiableAt (by norm_num))).deriv]
  refine ⟨hd.eq_of_nhds,?_⟩
  have h := (grid_second (hh s hs)).unique ((grid_second (hl s)).congr_of_eventuallyEq hd)
  rwa [grid_high_H hp hp' hu hs,zero_add] at h

theorem grid_jump (hp : -2 < p) (hp' : p < 2) (hu : |u| = 1) (hs : 0 < s)
    (hφ : ContDiffAt ℝ 2 φ (grid (u,s))) :
    normal (high p) φ (grid (u,s)) - normal (low p) φ (grid (u,s)) =
      -(u*width s) * (dx (high p) (grid (u,s)) - dx (low p) (grid (u,s)))^2 *
        φ (grid (u,s)) := by
  have hh : ContDiffAt ℝ 3 (high p) (grid (u,s)) :=
    (high_smooth hp hp' (grid_upper hu.le hs.le) (.inr hs.ne')).of_le le_top
  have hl : ContDiffAt ℝ 3 (low p) (grid (u,s)) :=
    (low_smooth hp hp' (grid_outer hu.ge) s).of_le
      (WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨he,h⟩ := grid_jets hp hp' hu hs
  rw [normal_formula hh hφ,normal_formula hl hφ,grid_accel,he,grid_high_H hp hp' hu hs]
  linear_combination -2 * dx (low p) (grid (u,s)) * φ (grid (u,s)) * h

#print axioms grid_jump
end Split509.Chart
