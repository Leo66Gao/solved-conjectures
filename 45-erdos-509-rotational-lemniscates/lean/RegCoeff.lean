import RegCrease
open Set Real Filter Topology MeasureTheory Metric
open scoped ContDiff
noncomputable section
namespace Split509.Chart
open Weak
variable {p x s : ℝ} {f φ : Test} {z : ℝ × ℝ}

/-- Select the smooth jet from the upper side of every crease. -/
def branch (p : ℝ) (z : ℝ × ℝ) : Test := if b z.1 ≤ z.2 then high p else low p
def A (p : ℝ) : Test := fun z => dx (branch p z) z ^ 2
def L (p : ℝ) : Test := fun z => 2 * dx (branch p z) z * ds (branch p z) z
def M (p : ℝ) : Test := fun z => ds (branch p z) z ^ 2

def action (f φ : Test) (z : ℝ × ℝ) :=
  dx f z ^ 2 * ds (ds φ) z - 2 * dx f z * ds f z * dx (ds φ) z + ds f z ^ 2 * dx (dx φ) z

lemma branch_action (p : ℝ) (φ : Test) (z : ℝ × ℝ) :
    action (branch p z) φ z = A p z * ds (ds φ) z -
      L p z * dx (ds φ) z + M p z * dx (dx φ) z := rfl

lemma branch_F (hp : -2 < p) (hp' : p < 2) (hs : 0 ≤ s) :
    F p x s = branch p (x,s) (x,s) := by
  unfold branch; dsimp only
  split_ifs with h
  · exact F_high hp hp' h
  · have hx : 2 ≤ |x| := by
      by_contra! h'
      have hz : b x = 0 := (slit_zero _).mpr (by simp [slit,h'.le])
      exact h (hz ▸ hs)
    exact F_low hp hp' hx hs (not_le.mp h).le

lemma measurable_dx (f : Test) : Measurable (dx f) :=
  (show Continuous (fun t : (ℝ × ℝ) →L[ℝ] ℝ => t (1,0)) by fun_prop).measurable.comp
    (measurable_fderiv ℝ f)

lemma measurable_ds (f : Test) : Measurable (ds f) :=
  (show Continuous (fun t : (ℝ × ℝ) →L[ℝ] ℝ => t (0,1)) by fun_prop).measurable.comp
    (measurable_fderiv ℝ f)

lemma measurable_branch (p : ℝ) (D : Test → Test) (hd : ∀ f, Measurable (D f)) :
    Measurable (fun z => D (branch p z) z) := by
  have he : (fun z => D (branch p z) z) =
      fun z => if b z.1 ≤ z.2 then D (high p) z else D (low p) z := by
    funext z;unfold branch;split_ifs <;>rfl
  rw [he]
  exact Measurable.ite (measurableSet_le (b_continuous.comp continuous_fst).measurable
    continuous_snd.measurable) (hd _) (hd _)

lemma measurable_A (p : ℝ) : Measurable (A p) :=
  (measurable_branch p dx measurable_dx).pow_const _

lemma measurable_M (p : ℝ) : Measurable (M p) :=
  (measurable_branch p ds measurable_ds).pow_const _

lemma measurable_L (p : ℝ) : Measurable (L p) :=
  (measurable_const.mul (measurable_branch p dx measurable_dx)).mul
    (measurable_branch p ds measurable_ds)

end Split509.Chart
