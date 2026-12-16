import Bridge
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Coordinate charts for the actual transplant of (7). No series at −2 is needed.
The confocal focal distances are exactly 2 cosh(s) ± x/cosh(s). This lets us
cancel the singular square roots in both the height and arcosh at once.
-/
open Set Real Filter Topology
noncomputable section
namespace Split509
variable {p x s : ℝ}

lemma b_continuous : Continuous b := by
  exact slit_continuous.comp (show Continuous (fun x => xy x 0) by simp; fun_prop)

lemma upper_abscissa (hb : b x ≤ s) : |x| ≤ 2 * cosh s := by
  have hc : cosh (b x) ≤ cosh s := cosh_le_cosh.mpr (by
    rw [abs_of_nonneg (show 0 ≤ b x from G_nonneg x 0)]
    exact hb.trans (le_abs_self _))
  rw [b,G,slitGreen,cosh_arcosh (major_ge _),major_formula,xy_zero,← Complex.ofReal_sub,
    ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hc
  rw [abs_le]
  constructor
  · linarith [neg_le_abs (x - -2),neg_le_abs (x-2)]
  · linarith [le_abs_self (x - -2),le_abs_self (x-2)]

def htSq (x s : ℝ) := (4 * cosh s ^ 2 - x^2) * (tanh s)^2
def focus (x s : ℝ) := 2 * cosh s + x / cosh s
def distP (p x s : ℝ) := √((x-p)^2 + htSq x s)
def axisP (p x s : ℝ) := (focus x s + distP p x s) / (p+2)

lemma height_sq (hb : b x ≤ s) : height x s ^ 2 = htSq x s := by
  have hc := upper_abscissa hb
  have h : x ^ 2 ≤ 4 * cosh s ^ 2 := by
    nlinarith [sq_abs x,abs_nonneg x,cosh_pos s]
  exact sq_sqrt (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))

lemma htSq_smooth (x s : ℝ) : ContDiffAt ℝ ⊤ (Function.uncurry htSq) (x,s) := by
  have hc := (cosh_pos s).ne'
  unfold Function.uncurry htSq
  simp only [tanh_eq_sinh_div_cosh]
  fun_prop (disch := assumption)

lemma focus_smooth (x s : ℝ) : ContDiffAt ℝ ⊤ (Function.uncurry focus) (x,s) := by
  have hc := (cosh_pos s).ne'
  unfold Function.uncurry focus
  fun_prop (disch := assumption)

lemma focus_sq (x s : ℝ) : (x - -2)^2 + htSq x s = focus x s ^ 2 := by
  have hc := cosh_pos s
  rw [htSq,focus,tanh_eq_sinh_div_cosh,div_pow,sinh_sq]
  field_simp
  ring

lemma bound_focus (hb : b x ≤ s) : -2 ≤ x / cosh s ∧ x / cosh s ≤ 2 := by
  obtain ⟨hl,hr⟩ := abs_le.mp (upper_abscissa hb)
  exact ⟨(le_div_iff₀ (cosh_pos _)).mpr (by linarith), (div_le_iff₀ (cosh_pos _)).mpr hr⟩

lemma focus_norm (hb : b x ≤ s) :
    ‖xy x (height x s) - ((-2:ℝ):ℂ)‖ = focus x s := by
  have hf : 0 ≤ focus x s := by
    unfold focus; linarith [one_le_cosh s,(bound_focus hb).1]
  rw [← sq_eq_sq₀ (norm_nonneg _) hf,xy_dist,height_sq hb,focus_sq]

lemma distP_norm (hb : b x ≤ s) (p : ℝ) :
    ‖xy x (height x s) - (p:ℂ)‖ = distP p x s := by
  rw [distP,← height_sq hb,← xy_dist,Real.sqrt_sq (norm_nonneg _)]

lemma focus_other (hb : b x ≤ s) :
    ‖xy x (height x s) - ((2:ℝ):ℂ)‖ = focus (-x) s := by
  have hf : 0 ≤ focus (-x) s := by
    rw [focus,neg_div]; linarith [one_le_cosh s,(bound_focus hb).2]
  rw [← sq_eq_sq₀ (norm_nonneg _) hf,xy_dist,height_sq hb,← focus_sq]
  simp only [htSq, neg_sq]
  ring

lemma G_height (hb : b x ≤ s) : G x (height x s) = s := by
  have hs : 0 ≤ s := (G_nonneg x 0).trans hb
  rw [G,slitGreen,major_formula,focus_norm hb,focus_other hb,
    show (focus x s + focus (-x) s) / 4 = cosh s by unfold focus; ring,arcosh_cosh hs]

lemma F_axis (hb : b x ≤ s) (p : ℝ) : F p x s = arcosh (axisP p x s) := by
  rw [F,if_pos hb,U,focus_norm hb,distP_norm hb,axisP]

lemma distP_pos (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s)
    (h : x ≠ p ∨ s ≠ 0) : 0 < distP p x s := by
  rw [← distP_norm hb,norm_pos_iff]
  intro hz
  have hx : x = p := by simpa using congrArg Complex.re (sub_eq_zero.mp hz)
  have he : height x s = 0 := by simpa using congrArg Complex.im (sub_eq_zero.mp hz)
  apply (h.resolve_left (not_not.mpr hx))
  rw [← G_height hb,he,hx]
  exact (slit_zero _).mpr (by simp [slit,abs_le,hp.le,hp'.le])

lemma distP_smooth (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s)
    (h : x ≠ p ∨ s ≠ 0) :
    ContDiffAt ℝ ⊤ (Function.uncurry (distP p)) (x,s) := by
  have hpos := distP_pos hp hp' hb h
  rw [distP,Real.sqrt_pos] at hpos
  refine ContDiffAt.sqrt (f := fun z : ℝ × ℝ => (z.1-p)^2 + htSq z.1 z.2)
    (ContDiffAt.add (by fun_prop) (htSq_smooth x s)) hpos.ne'

lemma axisP_smooth (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s)
    (h : x ≠ p ∨ s ≠ 0) :
    ContDiffAt ℝ ⊤ (Function.uncurry (axisP p)) (x,s) :=
  ((focus_smooth x s).add (distP_smooth hp hp' hb h)).div_const _

lemma axisP_large (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s)
    (h : p < x ∨ s ≠ 0) : 1 < axisP p x s := by
  have ha : 0 < p+2 := by linarith
  rw [axisP,lt_div_iff₀ ha,one_mul]
  have hx : p-x ≤ distP p x s := by
    rw [← distP_norm hb]
    have ht := Complex.abs_re_le_norm (xy x (height x s) - (p:ℂ))
    simp only [Complex.sub_re,xy_re,Complex.ofReal_re,abs_le] at ht
    linarith
  rcases h with hx'|hs
  · have hf : x+2 ≤ focus x s := by
      rw [← focus_norm hb]
      have ht := Complex.abs_re_le_norm (xy x (height x s) - ((-2:ℝ):ℂ))
      simp only [Complex.sub_re,xy_re,Complex.ofReal_re,abs_le] at ht
      linarith
    linarith [show 0 ≤ distP p x s from sqrt_nonneg _]
  have he : 1 < cosh s := one_lt_cosh.mpr hs
  rcases lt_or_ge (x / cosh s) 2 with hx'|hx'
  · have hf : x + 2 < focus x s := by
      have h := mul_pos (sub_pos.mpr he) (sub_pos.mpr hx')
      have hc := cosh_pos s
      unfold focus
      rw [sub_mul,mul_sub,mul_div_cancel₀ _ hc.ne'] at h
      linarith
    linarith
  · have hx'' := (le_div_iff₀ (cosh_pos _)).mp hx'
    have hpos : 2 < x := by linarith
    have hnn : 0 ≤ distP p x s := sqrt_nonneg _
    unfold focus; linarith

/-- The factor left when (cosh s − 1) is divided out of axisP − 1. -/
def axisCoef (p x s : ℝ) :=
  (2 - x / cosh s + (cosh s + 1) * (4 - (x / cosh s) ^ 2) / (distP p x s + (p-x))) / (p+2)

lemma axisCoef_pos (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hx : x < p) :
    0 < axisCoef p x s := by
  obtain ⟨hl,hr⟩ := bound_focus hb
  have hd : 0 < distP p x s + (p-x) :=
    add_pos_of_nonneg_of_pos (sqrt_nonneg _) (sub_pos.mpr hx)
  have he : x / cosh s < 2 := (div_lt_iff₀ (cosh_pos _)).mpr (by linarith [one_le_cosh s])
  have hc : 0 ≤ 4 - (x / cosh s) ^ 2 := by nlinarith
  unfold axisCoef
  exact div_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr he)
    (div_nonneg (mul_nonneg (by linarith [cosh_pos s]) hc) hd.le)) (by linarith)

lemma axisCoef_smooth (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hx : x < p) :
    ContDiffAt ℝ ⊤ (Function.uncurry (axisCoef p)) (x,s) := by
  have hd : 0 < distP p x s + (p-x) :=
    add_pos_of_nonneg_of_pos (sqrt_nonneg _) (sub_pos.mpr hx)
  have hc := (cosh_pos s).ne'
  have hu : ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => distP p z.1 z.2) (x,s) :=
    distP_smooth hp hp' hb (.inl hx.ne)
  unfold Function.uncurry axisCoef
  fun_prop (disch := first | exact hc | exact hd.ne')

lemma htSq_factor (x s : ℝ) :
    htSq x s = (cosh s-1)*((cosh s+1)*(4-(x / cosh s)^2)) := by
  have hc := cosh_pos s
  rw [htSq,tanh_eq_sinh_div_cosh,div_pow,sinh_sq]
  field_simp
  ring

lemma axis_factor (hp : -2 < p) (hb : b x ≤ s) (hx : x < p) :
    axisP p x s - 1 = (cosh s - 1) * axisCoef p x s := by
  have ha : 0 < p+2 := by linarith
  have hd : 0 < distP p x s + (p-x) :=
    add_pos_of_nonneg_of_pos (sqrt_nonneg _) (sub_pos.mpr hx)
  have hsq : (distP p x s) ^ 2 = (x-p)^2 + htSq x s := by
    rw [← distP_norm hb,xy_dist,height_sq hb]
  have h₁ : distP p x s - (p-x) =
      (cosh s-1) * ((cosh s+1)*(4-(x / cosh s)^2)) / (distP p x s + (p-x)) := by
    rw [eq_div_iff hd.ne',← htSq_factor]
    nlinarith
  have h₂ : focus x s - (x+2) = (cosh s-1) * (2-x / cosh s) := by
    have hc := cosh_pos s
    rw [focus]; field_simp; ring
  unfold axisP axisCoef
  rw [← mul_div_assoc, mul_add,← h₂,← mul_div_assoc,← h₁]
  field_simp
  ring

def axisBranch (p x s : ℝ) :=
  log (axisP p x s + sinh (s/2) * √(2 * axisCoef p x s * (axisP p x s + 1)))

lemma axis_square (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hx : x < p) :
    √(axisP p x s ^ 2 - 1) =
      sinh (s/2) * √(2 * axisCoef p x s * (axisP p x s + 1)) := by
  have ht := axisCoef_pos hp hp' hb hx
  have hs : 0 ≤ s := (G_nonneg x 0).trans hb
  have hn := sinh_nonneg_iff.mpr (show 0 ≤ s/2 by positivity)
  have he : 1 ≤ axisP p x s :=
    sub_nonneg.mp ((axis_factor hp hb hx).symm ▸
      mul_nonneg (sub_nonneg.mpr (one_le_cosh s)) ht.le)
  have htrig : cosh s - 1 = 2*sinh (s/2)^2 := by
    have hu := cosh_two_mul (s/2)
    rw [show 2*(s/2) = s by ring,cosh_sq] at hu
    linarith
  have hq := axis_factor hp hb hx
  rw [htrig] at hq
  rw [← sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg hn (sqrt_nonneg _)),
    sq_sqrt (by nlinarith),mul_pow,sq_sqrt (by positivity)]
  linear_combination (axisP p x s + 1) * hq

lemma F_axisBranch (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hx : x < p) :
    F p x s = axisBranch p x s := by
  rw [F_axis hb,arcosh,axis_square hp hp' hb hx,axisBranch]

lemma axisBranch_smooth (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hx : x < p) :
    ContDiffAt ℝ ⊤ (Function.uncurry (axisBranch p)) (x,s) := by
  have hq : ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => axisP p z.1 z.2) (x,s) :=
    axisP_smooth hp hp' hb (.inl hx.ne)
  have ha : ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => axisCoef p z.1 z.2) (x,s) :=
    axisCoef_smooth hp hp' hb hx
  have ht := axisCoef_pos hp hp' hb hx
  have hs : 0 ≤ s := (G_nonneg x 0).trans hb
  have hn := sinh_nonneg_iff.mpr (show 0 ≤ s/2 by positivity)
  have he : 1 ≤ axisP p x s := by
    rw [← sub_nonneg,axis_factor hp hb hx]
    exact mul_nonneg (sub_nonneg.mpr (one_le_cosh s)) ht.le
  unfold Function.uncurry axisBranch
  apply ContDiffAt.log
  · refine hq.add (ContDiffAt.mul (by fun_prop) (ContDiffAt.sqrt ?_ ?_))
    · exact (contDiffAt_const.mul ha).mul (hq.add contDiffAt_const)
    · dsimp; positivity
  · dsimp; positivity

theorem F_upper_extension (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s)
    (h : x ≠ p ∨ s ≠ 0) :
    ∃ f : ℝ × ℝ → ℝ, ContDiffAt ℝ ⊤ f (x,s) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (x,s), b z.1 ≤ z.2 → F p z.1 z.2 = f z := by
  rcases lt_or_ge x p with hx|hx
  · refine ⟨_,axisBranch_smooth hp hp' hb hx,?_⟩
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hx)] with z hz h'
    exact F_axisBranch hp hp' h' hz
  have hq := axisP_smooth hp hp' hb h
  have hi := axisP_large hp hp' hb (h.imp_left (fun hn => lt_of_le_of_ne hx hn.symm))
  exact ⟨_, (contDiffAt_arcosh (n := ⊤) (x := Function.uncurry (axisP p) (x,s))
    hi).fun_comp _ hq, Eventually.of_forall fun _ h' => F_axis h' _⟩

#print axioms F_upper_extension
end Split509

