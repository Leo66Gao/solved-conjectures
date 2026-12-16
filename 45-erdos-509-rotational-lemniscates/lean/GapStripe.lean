import Quadratic
import HQuad
import RegUpper
import Mathlib.Analysis.Convex.Deriv
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}



def slitBranch (u : ℝ × ℝ) :=
  let A := major (xy u.1 u.2)
  log (A + u.2 * A / √(4*A^2 - u.1^2))

lemma branch_value (hx : |x| < 2) (hy : 0 ≤ y) : slitBranch (x,y) = G x y := by
  let A := major (xy x y)
  have ha : 1 ≤ A := major_ge _
  have hap : 0 < A := by linarith
  have hh : 0 < 4*A^2 - x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have hc : cosh (G x y) = A := cosh_arcosh ha
  have hu := congrArg (fun h => h^2) (height_of_G x y)
  have hb : b x ≤ G x y := vertical_mono (by simp) x
  simp only [height_sq hb,htSq, tanh_eq_sinh_div_cosh, div_pow, sinh_sq, hc, sq_abs] at hu
  have hs : y * A / √(4*A^2 - x^2) = √(A^2-1) := by
    rw [← sq_eq_sq₀ (by positivity) (sqrt_nonneg _),div_pow,sq_sqrt hh.le,
      sq_sqrt (by nlinarith : 0 ≤ A^2-1),div_eq_iff hh.ne',mul_pow]
    rw [← mul_div_assoc,div_eq_iff (by positivity : A^2 ≠ 0)] at hu
    linarith
  change log (A + y*A / √(4*A^2-x^2)) = arcosh A
  rw [hs,arcosh]

lemma branch_smooth (hp : -2 < p) (hp' : p < 2) : ContDiffAt ℝ 1 slitBranch (p,0) := by
  let A (u : ℝ × ℝ) := major (xy u.1 u.2)
  have h1 : xy p 0 + 2 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
    linarith
  have h2 : xy p 0 - 2 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
    linarith
  have hc : ContDiffAt ℝ 1 A (p,0) := by
    let j (u : ℝ × ℝ) := xy u.1 u.2
    have hj : ContDiffAt ℝ 1 j (p,0) := by
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd).mul contDiffAt_const)
    exact (((hj.add contDiffAt_const).norm ℂ h1).add
      ((hj.sub contDiffAt_const).norm ℂ h2)).div_const _
  have ha : 1 ≤ A (p,0) := major_ge _
  have hp0 : 0 < 4*A (p,0)^2 - p^2 := by nlinarith
  have hd : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => √(4*A u^2-u.1^2)) (p,0) :=
    ContDiffAt.sqrt (by fun_prop) hp0.ne'
  exact (hc.add ((contDiffAt_snd.mul hc).div hd (sqrt_pos.mpr hp0).ne')).log
    (by simp only [Pi.div_apply,zero_mul,zero_div,add_zero];linarith)

lemma G_central (hp : -2 < p) (hp' : p < 2) :
    ∃ L ≥ 0, ∃ d > 0, ∀ x v y : ℝ, |x-p| ≤ d → |v-p| ≤ d → |y| ≤ d →
      |G x y - G v y| ≤ L*|x-v| := by
  obtain ⟨K,U,hU,hK⟩ := (branch_smooth hp hp').exists_lipschitzOnWith
  obtain ⟨D,hD,hu⟩ := nhds_basis_closedBall.mem_iff.mp hU
  have h : |p| < 2 := abs_lt.mpr ⟨hp,hp'⟩
  let d := min D ((2-|p|)/2)
  refine ⟨K,K.coe_nonneg,d,lt_min hD (by linarith),?_⟩
  intro x v y hx hv hy
  have hxy (t : ℝ) (ht : |t-p| ≤ d) : (t,|y|) ∈ U := by
    apply hu
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_abs]
    exact (max_le ht hy).trans (min_le_left _ _)
  have he (t : ℝ) (ht : |t-p| ≤ d) : slitBranch (t,|y|) = G t y := by
    have hh : |t| < 2 := by
      have hh := ht.trans (min_le_right _ _)
      linarith [abs_sub_abs_le_abs_sub t p]
    rw [branch_value hh (abs_nonneg _)]
    exact le_antisymm (vertical_mono (by simp) t) (vertical_mono (by simp) t)
  have hh := hK.dist_le_mul _ (hxy x hx) _ (hxy v hv)
  simpa only [he x hx,he v hv,Prod.dist_eq,dist_self,max_eq_left (abs_nonneg (x-v)),
    Real.dist_eq] using hh

lemma Balanced.gap_stripe (hb : Balanced q r) (hs : StarInput (profile q r) p) :
    ∃ d > 0, ∀ x y, |x-p| ≤ d → d < profile q r x y := by
  let g := profile q r
  have hc := (profile_growth hb.degree hb.radius).cont
  obtain ⟨B,hB⟩ := (profile_growth hb.degree hb.radius).large 1
  let E := Icc (-B) B
  let V := {u : (ℝ × ℝ) × ℝ | u.1.2 < g u.1.1 u.2}
  have ho : IsOpen V := isOpen_lt (continuous_snd.comp continuous_fst)
    (hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have hi : ({(p,0)} : Set (ℝ × ℝ)) ×ˢ E ⊆ V := by
    rintro ⟨⟨x,s⟩,y⟩ ⟨h,_⟩
    obtain ⟨rfl,rfl⟩ : x = p ∧ s = 0 := by simpa using h
    exact green_pos hb.degree hb.radius (gap hb.degree hb.radius hs y)
  obtain ⟨U,T,ho',_,hu,ht,he⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hi
  obtain ⟨D,hD,hU⟩ := nhds_basis_closedBall.mem_iff.mp
    (ho'.mem_nhds (hu (mem_singleton _)))
  let d := min 1 D
  have hd : 0 < d := lt_min zero_lt_one hD
  refine ⟨d,hd,?_⟩
  intro x y hx
  by_contra! h
  have hy : y ∈ E := abs_le.mp (hB x y (h.trans (min_le_left _ _)))
  have hh : (x,d) ∈ U := by
    apply hU
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hd]
    exact (max_le hx le_rfl).trans (min_le_right _ _)
  exact h.not_gt (he (show ((x,d),y) ∈ U ×ˢ T from ⟨hh,ht hy⟩))
#print axioms G_central
#print axioms Balanced.gap_stripe
end Split509
