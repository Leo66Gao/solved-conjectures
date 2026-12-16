import RegDensity
/-!
Second-order jets on the confocal crease. The tangential Hessian of
the upper chart vanishes by harmonicity and evenness of G. The second
trace derivative is therefore b'' F_s⁺; no differentiation of √height.
-/
open Set Real Filter Topology MeasureTheory InnerProductSpace
open scoped ContDiff
noncomputable section
namespace Split509
namespace Chart
open Weak
variable {p x s : ℝ} {f g : Test}

lemma b_pos (hx : 2 < |x|) : 0 < b x :=
  lt_of_le_of_ne (G_nonneg x 0) fun h => not_le.mpr hx (by
    simpa [slit] using ((slit_zero _).mp h.symm).2)

lemma b_right (hx : 2 ≤ x) : b x = arcosh (x/2) := by
  rw [b,G,slitGreen,major_formula,xy_zero,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ x - -2),abs_of_nonneg (by linarith : 0 ≤ x-2)]
  congr 1;ring

lemma b_side (hx : 2 < |x|) :
    ∃ c : ℝ, 1 < c*x ∧ b =ᶠ[𝓝 x] fun u => arcosh (c*u) := by
  rcases lt_abs.mp hx with h|h
  · refine ⟨1/2, by linarith,?_⟩
    filter_upwards [lt_mem_nhds h] with u hu
    rw [b_right hu.le];congr 1;ring
  · refine ⟨-1/2, by linarith,?_⟩
    filter_upwards [gt_mem_nhds (show x < -2 by linarith)] with u hu
    rw [b_left hu.le];congr 1;ring

lemma b_smooth (hx : 2 < |x|) : ContDiffAt ℝ ⊤ b x := by
  obtain ⟨c,hc,he⟩ := b_side hx
  exact ((contDiffAt_arcosh hc).fun_comp x (f := fun u => c*u) (by fun_prop)).congr_of_eventuallyEq he

lemma b_concave (hx : 2 < |x|) : deriv (deriv b) x ≤ 0 := by
  obtain ⟨c,hc,he⟩ := b_side hx
  have hc' : ∀ᶠ u in 𝓝 x, 1 < c*u :=
    (show ContinuousAt (fun u => c*u) x by fun_prop).eventually (lt_mem_nhds hc)
  have he' : (fun t => cosh (b t)) =ᶠ[𝓝 x] fun u => c*u := by
    filter_upwards [he,hc'] with u hu hv
    rw [hu,cosh_arcosh hv.le]
  have hb := b_smooth hx
  have hd : (fun t => sinh (b t)*deriv b t) =ᶠ[𝓝 x] fun _ => c := by
    filter_upwards [he'.deriv,hb.eventually (by simp)] with u hu hv
    rw [← ((hv.differentiableAt (by simp)).hasDerivAt.cosh.deriv),hu,
      ((hasDerivAt_id' u).const_mul c).deriv,mul_one]
  have h := (hb.differentiableAt (by simp)).hasDerivAt.sinh.fun_mul
    (((hb.derivWithin (by simp : (1:ℕ∞ω)+1 ≤ ⊤)).differentiableAt one_ne_zero).hasDerivAt)
  have h' := h.deriv
  rw [hd.deriv_eq,deriv_const'] at h'
  apply nonpos_of_mul_nonpos_right _ (sinh_pos_iff.mpr (b_pos hx))
  linarith [mul_nonneg (cosh_pos (b x)).le (sq_nonneg (deriv b x))]

lemma b_dx (hx : 2 < |x|) : deriv b x = ed 1 slitGreen (xy x 0) := by
  have hd := (slit_off.harmonic _ (b_pos hx).ne').1.differentiableAt (by norm_num)
  have he : HasDerivAt (fun t => xy t 0) 1 x := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := x))
  exact (hd.hasFDerivAt.comp_hasDerivAt x he).deriv

lemma b_dy (hx : 2 < |x|) : ed Complex.I slitGreen (xy x 0) = 0 := by
  have hd := (slit_off.harmonic _ (b_pos hx).ne').1.differentiableAt (by norm_num)
  have he : HasDerivAt (xy x) Complex.I 0 := by
    unfold xy
    simpa only [Complex.real_smul,Complex.ofReal_one,one_mul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const Complex.I).const_add (x:ℂ))
  have hm : IsLocalMin (G x) 0 :=
    Eventually.of_forall (fun t => vertical_mono (by simp) x)
  exact hm.hasDerivAt_eq_zero (hd.hasFDerivAt.comp_hasDerivAt 0 he)

def td (f : Test) (x : ℝ) :=
  dx f (x,b x) + deriv b x * ds f (x,b x)

def th (f : Test) (x : ℝ) :=
  dx (dx f) (x,b x) + 2 * deriv b x * dx (ds f) (x,b x) +
    (deriv b x)^2 * ds (ds f) (x,b x)

lemma trace_first (hx : 2 < |x|) (hf : DifferentiableAt ℝ f (x,b x)) :
    HasDerivAt (fun u => f (u,b u)) (td f x) x := by
  have hb := ((b_smooth hx).differentiableAt (by simp)).hasDerivAt
  have h := hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk hb)
  rw [show ((1,deriv b x) : ℝ × ℝ) = (1,0) + deriv b x • ((0,1) : ℝ × ℝ)
    by ext <;> simp,map_add,map_smul] at h
  exact h

lemma trace_second (hx : 2 < |x|) (hf : ContDiffAt ℝ 2 f (x,b x)) :
    HasDerivAt (td f) (th f x + deriv (deriv b) x * ds f (x,b x)) x := by
  have h₁ := trace_first hx ((dx_smooth (n := 1) (hf.of_le (by norm_num))).differentiableAt one_ne_zero)
  have h₂ := trace_first hx ((ds_smooth (n := 1) (hf.of_le (by norm_num))).differentiableAt one_ne_zero)
  have hb := (((b_smooth hx).derivWithin (by simp : (1:ℕ∞ω)+1 ≤ ⊤)).differentiableAt one_ne_zero).hasDerivAt
  convert! h₁.add (hb.fun_mul h₂) using 1
  unfold td th
  rw [← mixed hf]
  ring

lemma trace_equal (hx : 2 < |x|) (hf : ContDiffAt ℝ 2 f (x,b x))
    (hg : ContDiffAt ℝ 2 g (x,b x))
    (he : (fun t => f (t,b t)) =ᶠ[𝓝 x] fun t => g (t,b t)) :
    td f x = td g x ∧
      th f x + deriv (deriv b) x * ds f (x,b x) = th g x + deriv (deriv b) x * ds g (x,b x) := by
  have hc : ContinuousAt (fun t => (t,b t)) x := continuousAt_id.prodMk_nhds b_continuous.continuousAt
  have ht : td f =ᶠ[𝓝 x] td g := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx), he.deriv,
      hc.eventually (hf.eventually (by norm_num)),hc.eventually (hg.eventually (by norm_num))]
      with u hu he hf' hg'
    rw [← (trace_first hu (hf'.differentiableAt (by norm_num))).deriv,he,
      (trace_first hu (hg'.differentiableAt (by norm_num))).deriv]
  exact ⟨ht.eq_of_nhds, (trace_second hx hf).unique
    ((trace_second hx hg).congr_of_eventuallyEq ht)⟩

lemma crease_upper (hp : -2 < p) (hp' : p < 2) (hx : 2 < |x|)
    (hf : ContDiffAt ℝ 2 f (x,b x))
    (he : ∀ᶠ u : ℝ × ℝ in 𝓝 (x,b x), b u.1 ≤ u.2 → F p u.1 u.2 = f u) :
    th f x = 0 := by
  have h := upper_PDE hp hp' le_rfl (b_pos hx) hf he
  have hh : height x (b x) = 0 := by rw [b,height_of_G,abs_zero]
  dsimp only at h
  rw [hh,b_dy hx,zero_pow (by decide : 2 ≠ 0),add_zero,← b_dx hx] at h
  exact h

/-- Canonical upper and lower branches, in a neighbourhood of their respective
closed domains away from the single pole. Values outside those neighbourhoods
are immaterial. -/
def high (p : ℝ) : Test := fun u =>
  if u.1 < p then axisBranch p u.1 u.2 else arcosh (axisP p u.1 u.2)
def low (p : ℝ) : Test := fun u =>
  if u.1 < 0 then u.2 * leftSlope p u.1 else arcosh ((2*u.1+2-p)/(p+2))

lemma F_high (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) :
    F p x s = high p (x,s) := by
  by_cases hx : x < p
  · exact (F_axisBranch hp hp' hb hx).trans (if_pos hx).symm
  exact (F_axis hb p).trans (if_neg hx).symm

lemma F_low (hp : -2 < p) (hp' : p < 2) (hx : 2 ≤ |x|) (hs : 0 ≤ s) (hu : s ≤ b x) :
    F p x s = low p (x,s) := by
  rcases le_abs'.mp hx with h|h
  · exact (F_left hp h hs hu).trans (if_pos (show x < 0 by linarith)).symm
  exact (F_right hp' h hu).trans (if_neg (show ¬x < 0 by linarith)).symm

lemma high_smooth (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hn : x ≠ p ∨ s ≠ 0) :
    ContDiffAt ℝ ⊤ (high p) (x,s) := by
  rcases lt_trichotomy x p with h|h|h
  · apply (axisBranch_smooth hp hp' hb h).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds h)] with u hu
    exact if_pos hu
  · subst x
    have h₀ : b p = 0 := (slit_zero _).mpr (by simp [slit,abs_le,hp.le,hp'.le])
    have hlt : b p < s := lt_of_le_of_ne hb (by rw [h₀];exact (hn.resolve_left (by simp)).symm)
    obtain ⟨f,hf,he⟩ := F_upper_extension hp hp' hb hn
    apply hf.congr_of_eventuallyEq
    filter_upwards [(b_continuous.comp continuous_fst).continuousAt.eventually_lt
      continuousAt_snd hlt,he] with u hu hv
    exact (F_high hp hp' hu.le).symm.trans (hv hu.le)
  · have hh := axisP_large hp hp' hb (.inl h)
    apply ((contDiffAt_arcosh (n := ⊤) hh).fun_comp (x,s)
      (f := Function.uncurry (axisP p)) (axisP_smooth hp hp' hb hn)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h)] with u hu
    exact if_neg hu.not_gt

lemma low_smooth (hp : -2 < p) (hp' : p < 2) (hx : 2 ≤ |x|) (s : ℝ) :
    ContDiffAt ℝ ∞ (low p) (x,s) := by
  rcases le_abs'.mp hx with h|h
  · refine (show ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => z.2 * leftSlope p z.1) (x,s) from
      contDiffAt_snd.mul ((leftSlope_smooth hp h).fun_comp (x,s) (f := Prod.fst)
        contDiffAt_fst)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds (show x < 0 by linarith))] with u hu
    exact if_pos hu
  · have hh : 1 < (2*x+2-p)/(p+2) := (lt_div_iff₀ (by linarith : 0 < p+2)).mpr (by linarith)
    refine ((contDiffAt_arcosh hh).fun_comp (x,s) (f := fun z : ℝ × ℝ =>
      (2*z.1+2-p)/(p+2)) (by fun_prop)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds (show 0 < x by linarith))] with u hu
    exact if_neg hu.not_gt

lemma low_trace (hp : -2 < p) (hp' : p < 2) (hx : 2 ≤ |x|) :
    high p (x,b x) = low p (x,b x) := by
  rw [← F_high hp hp' le_rfl,← F_low hp hp' hx (show 0 ≤ b x from G_nonneg x 0) le_rfl]

lemma crease_high (hp : -2 < p) (hp' : p < 2) (hx : 2 < |x|) :
    th (high p) x = 0 :=
  crease_upper hp hp' hx ((high_smooth hp hp' le_rfl (.inr (b_pos hx).ne')).of_le le_top)
    (Eventually.of_forall fun _ hb => F_high hp hp' hb)

theorem crease_traces (hp : -2 < p) (hp' : p < 2) (hx : 2 < |x|) :
    td (high p) x = td (low p) x ∧
      deriv (deriv b) x * ds (high p) (x,b x) =
        th (low p) x + deriv (deriv b) x * ds (low p) (x,b x) := by
  have he : (fun t => high p (t,b t)) =ᶠ[𝓝 x] fun t => low p (t,b t) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with t ht
    exact low_trace hp hp' ht.le
  have h := trace_equal hx ((high_smooth hp hp' le_rfl (.inr (b_pos hx).ne')).of_le le_top)
    ((low_smooth hp hp' hx.le _).of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) he
  rwa [crease_high hp hp' hx,zero_add] at h

lemma ds_vertical (hf : DifferentiableAt ℝ f (x,s)) :
    HasDerivAt (fun t => f (x,t)) (ds f (x,s)) s :=
  hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' s))

lemma low_ss (hp : -2 < p) (hp' : p < 2) (hx : 2 ≤ |x|) (s : ℝ) :
    ds (ds (low p)) (x,s) = 0 := by
  let c := if x < 0 then leftSlope p x else 0
  have h : (fun t => ds (low p) (x,t)) = fun _ => c := by
    funext t
    rw [← (ds_vertical ((low_smooth hp hp' hx t).differentiableAt (by simp))).deriv]
    simp only [low,c]
    split_ifs <;> simp
  have h₁ := (low_smooth hp hp' hx s).of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have h₂ := (ds_smooth (n := 1) (h₁.of_le (by norm_num))).differentiableAt one_ne_zero
  rw [← (ds_vertical h₂).deriv,h,deriv_const']

lemma low_nonneg (hp : -2 < p) (hp' : p < 2) (hx : 2 ≤ |x|) (s : ℝ) :
    0 ≤ density (low p) (x,s) := by
  rw [density,low_ss hp hp' hx,zero_mul,sub_zero]
  positivity

lemma high_nonneg (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hs : 0 < s) :
    0 ≤ density (high p) (x,s) :=
  upper_nonneg hp hp' hb hs ((high_smooth hp hp' hb (.inr hs.ne')).of_le le_top)
    (Eventually.of_forall fun _ h => F_high hp hp' h)

/-- Singular contribution carried by s=b(x), including the exact coefficient. -/
def singular (p x : ℝ) :=
  -deriv (deriv b) x * (ds (high p) (x,b x) - ds (low p) (x,b x))^2

lemma singular_nonneg (hx : 2 < |x|) (p : ℝ) : 0 ≤ singular p x :=
  mul_nonneg (neg_nonneg.mpr (b_concave hx)) (sq_nonneg _)

/-- Boundary flux after subtracting the tangential primitive. The input
a=φ, c=φ_s are test values at the crease. -/
def boundary (f : Test) (x a c : ℝ) :=
  -(td f x)^2 * c -
    (2 * ds f (x,b x) * th f x + deriv (deriv b) x * ds f (x,b x)^2) * a

theorem jump (hp : -2 < p) (hp' : p < 2) (hx : 2 < |x|) (a c : ℝ) :
    boundary (high p) x a c - boundary (low p) x a c = singular p x * a := by
  obtain ⟨he,h⟩ := crease_traces hp hp' hx
  unfold boundary singular
  rw [he,crease_high hp hp' hx]
  linear_combination -2 * ds (low p) (x,b x) * a * h

end Chart
#print axioms Chart.jump
#print axioms Chart.singular_nonneg
#print axioms Chart.low_nonneg
end Split509
