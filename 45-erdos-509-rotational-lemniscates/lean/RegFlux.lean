import RegCoeff
/-!
Double-curl identity for the graph tensor, in divergence form. The correction
by a curl makes the flux through a confocal boundary depend only on the jump
of a first derivative, without differentiating singular coordinates.
-/
open Set Real Filter Topology MeasureTheory Metric
open scoped ContDiff
noncomputable section
namespace Split509.Chart
open Weak
variable {p x s : ℝ} {f g φ : Test} {z : ℝ × ℝ}

lemma dx_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx (fun u => f u * g u) z = f z * dx g z + g z * dx f z := by
  simp only [dx,fderiv_fun_mul hf hg,add_apply,smul_apply,smul_eq_mul]

lemma ds_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ds (fun u => f u * g u) z = f z * ds g z + g z * ds f z := by
  simp only [ds,fderiv_fun_mul hf hg,add_apply,smul_apply,smul_eq_mul]

lemma dx_sum (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx (fun u => f u + g u) z = dx f z + dx g z := by
  simp only [dx,fderiv_fun_add hf hg,add_apply]

lemma ds_sum (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ds (fun u => f u + g u) z = ds f z + ds g z := by
  simp only [ds,fderiv_fun_add hf hg,add_apply]

lemma dx_minus (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx (fun u => f u - g u) z = dx f z - dx g z := by
  simp only [dx,fderiv_fun_sub hf hg,sub_apply]

lemma ds_minus (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ds (fun u => f u - g u) z = ds f z - ds g z := by
  simp only [ds,fderiv_fun_sub hf hg,sub_apply]

def rawX (f φ : Test) : Test := fun z =>
  ds f z * ds f z * dx φ z - dx f z * ds f z * ds φ z +
    (dx f z * ds (ds f) z - ds f z * ds (dx f) z) * φ z
def rawS (f φ : Test) : Test := fun z =>
  dx f z * dx f z * ds φ z - ds f z * dx f z * dx φ z +
    (ds f z * dx (dx f) z - dx f z * dx (ds f) z) * φ z

lemma dx_two (hf : ContDiffAt ℝ 3 f z) : ContDiffAt ℝ 2 (dx f) z :=
  dx_smooth (hf.of_le (by norm_num))
lemma ds_two (hf : ContDiffAt ℝ 3 f z) : ContDiffAt ℝ 2 (ds f) z :=
  ds_smooth (hf.of_le (by norm_num))
lemma dx_one (hf : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (dx f) z :=
  dx_smooth (hf.of_le (by norm_num))
lemma ds_one (hf : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (ds f) z :=
  ds_smooth (hf.of_le (by norm_num))

lemma rawX_smooth (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    ContDiffAt ℝ 1 (rawX f φ) z := by
  have ha := dx_one (hf.of_le (by norm_num))
  have hu := ds_one (hf.of_le (by norm_num))
  exact (((hu.mul hu).mul (dx_one hφ)).sub ((ha.mul hu).mul (ds_one hφ))).add
    (((ha.mul (ds_one (ds_two hf))).sub
      (hu.mul (ds_one (dx_two hf)))).mul (hφ.of_le (by norm_num)))

lemma rawS_smooth (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    ContDiffAt ℝ 1 (rawS f φ) z := by
  have ha := dx_one (hf.of_le (by norm_num))
  have hu := ds_one (hf.of_le (by norm_num))
  exact (((ha.mul ha).mul (ds_one hφ)).sub ((hu.mul ha).mul (dx_one hφ))).add
    (((hu.mul (dx_one (dx_two hf))).sub
      (ha.mul (dx_one (ds_two hf)))).mul (hφ.of_le (by norm_num)))

set_option maxHeartbeats 800000 in
lemma raw_div (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    dx (rawX f φ) z + ds (rawS f φ) z = action f φ z - density f z * φ z := by
  have h₁ := (dx_two hf).differentiableAt (by norm_num)
  have h₂ := (ds_two hf).differentiableAt (by norm_num)
  have h₃ := (dx_one (dx_two hf)).differentiableAt one_ne_zero
  have h₄ := (dx_one (ds_two hf)).differentiableAt one_ne_zero
  have h₅ := (ds_one (dx_two hf)).differentiableAt one_ne_zero
  have h₆ := (ds_one (ds_two hf)).differentiableAt one_ne_zero
  have h₇ := (dx_one hφ).differentiableAt one_ne_zero
  have h₈ := (ds_one hφ).differentiableAt one_ne_zero
  have h₉ := hφ.differentiableAt (by norm_num)
  unfold rawX rawS action density
  simp (disch := repeat' first | assumption | apply DifferentiableAt.fun_mul | apply DifferentiableAt.fun_sub | apply DifferentiableAt.fun_add) only [dx_sum,ds_sum,dx_minus,ds_minus,dx_mul,ds_mul]
  rw [mixed (ds_two hf),mixed (dx_two hf),← mixed (hf.of_le (by norm_num)),← mixed hφ]
  ring

def speed : Test := fun z => z.1 * (sinh z.2 / cosh z.2)
def curlTerm (f φ : Test) : Test := fun z =>
  (ds f z + speed z * dx f z) * dx f z * φ z
def fluxX (f φ : Test) : Test := fun z => rawX f φ z + ds (curlTerm f φ) z
def fluxS (f φ : Test) : Test := fun z => rawS f φ z - dx (curlTerm f φ) z

lemma speed_smooth (z : ℝ × ℝ) : ContDiffAt ℝ ⊤ speed z := by
  unfold speed;fun_prop (disch := exact (cosh_pos _).ne')

lemma curl_smooth (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    ContDiffAt ℝ 2 (curlTerm f φ) z :=
  (((ds_two hf).add (((speed_smooth z).of_le le_top).mul (dx_two hf))).mul (dx_two hf)).mul hφ

lemma fluxX_smooth (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    ContDiffAt ℝ 1 (fluxX f φ) z :=
  (rawX_smooth hf hφ).add (ds_one (curl_smooth hf hφ))

lemma fluxS_smooth (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    ContDiffAt ℝ 1 (fluxS f φ) z :=
  (rawS_smooth hf hφ).sub (dx_one (curl_smooth hf hφ))

theorem flux_div (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    dx (fluxX f φ) z + ds (fluxS f φ) z = action f φ z - density f z * φ z := by
  have hc := curl_smooth hf hφ
  unfold fluxX fluxS
  rw [dx_sum ((rawX_smooth hf hφ).differentiableAt one_ne_zero)
    ((ds_one hc).differentiableAt one_ne_zero),
    ds_minus ((rawS_smooth hf hφ).differentiableAt one_ne_zero)
    ((dx_one hc).differentiableAt one_ne_zero),mixed hc]
  linarith [raw_div hf hφ]

lemma fluxX_formula (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    fluxX f φ z = ds f z ^ 2 * dx φ z + speed z * dx f z ^ 2 * ds φ z +
      (2 * dx f z * ds (ds f) z + ds speed z * dx f z ^ 2 +
        2 * speed z * dx f z * dx (ds f) z) * φ z := by
  have h₁ := (dx_two hf).differentiableAt (by norm_num)
  have h₂ := (ds_two hf).differentiableAt (by norm_num)
  have h₃ := (speed_smooth z).differentiableAt (by simp)
  have h₄ := hφ.differentiableAt (by norm_num)
  unfold fluxX curlTerm rawX
  simp (disch := repeat' first | assumption | apply DifferentiableAt.fun_mul |
    apply DifferentiableAt.fun_add) only [ds_sum,ds_mul]
  rw [← mixed (hf.of_le (by norm_num))]
  ring

lemma fluxS_formula (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    fluxS f φ z = dx f z ^ 2 * ds φ z -
      (2 * dx f z * ds f z + speed z * dx f z ^ 2) * dx φ z -
      (2 * dx f z * (dx (ds f) z + speed z * dx (dx f) z) + dx speed z * dx f z ^ 2) * φ z := by
  have h₁ := (dx_two hf).differentiableAt (by norm_num)
  have h₂ := (ds_two hf).differentiableAt (by norm_num)
  have h₃ := (speed_smooth z).differentiableAt (by simp)
  have h₄ := hφ.differentiableAt (by norm_num)
  unfold fluxS curlTerm rawS
  simp (disch := repeat' first | assumption | apply DifferentiableAt.fun_mul |
    apply DifferentiableAt.fun_add) only [dx_sum,dx_mul]
  ring

def moving (f : Test) (z : ℝ × ℝ) := ds f z + speed z * dx f z
def movingH (f : Test) (z : ℝ × ℝ) := ds (ds f) z +
  2 * speed z * dx (ds f) z + (speed z)^2 * dx (dx f) z
def normal (f φ : Test) (z : ℝ × ℝ) := speed z * fluxS f φ z - fluxX f φ z

lemma normal_formula (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    normal f φ z = -(moving f z)^2 * dx φ z -
      (2 * dx f z * movingH f z + (ds speed z + speed z * dx speed z) * dx f z ^ 2) * φ z := by
  rw [normal,fluxX_formula hf hφ,fluxS_formula hf hφ]
  unfold moving movingH
  ring

#print axioms flux_div
#print axioms normal_formula
end Split509.Chart
