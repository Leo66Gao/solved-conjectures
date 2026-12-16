import WeakExhaust
open Real Set Metric Filter Topology MeasureTheory Bornology
open scoped ContDiff
noncomputable section
namespace Split509.Weak
namespace Curtain
variable {f : ℝ → ℝ} {a b c d t x y s B D C p R S K : ℝ}

lemma d_inf (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (show ContDiff ℝ (∞+1) f by simpa using hf).deriv'

lemma hder (hf : ContDiff ℝ ∞ f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (hf.differentiable (by simp) _).hasDerivAt

lemma dflat {v : ℝ} (he : f =ᶠ[𝓝 x] fun _ => v) :
    deriv f x = 0 ∧ deriv (deriv f) x = 0 := by
  rw [he.deriv_eq, he.deriv.deriv_eq]
  simp

lemma ramp_c : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff

lemma ramp_b : ∃ B > 0, ∀ x, |deriv smoothTransition x| ≤ B ∧
    |deriv (deriv smoothTransition) x| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (d_inf ramp_c).continuous.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (d_inf (d_inf ramp_c)).continuous.continuousOn
  refine ⟨|B|+|D|+1,by positivity,fun x => ?_⟩
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · simp only [Real.norm_eq_abs] at hB hD
    exact ⟨(hB _ hx).trans (by linarith [le_abs_self B,abs_nonneg D]),
      (hD _ hx).trans (by linarith [le_abs_self D,abs_nonneg B])⟩
  have he : ∃ v, smoothTransition =ᶠ[𝓝 x] fun _ => (v : ℝ) := by
    rcases not_and_or.mp hx with ha|ha
    · exact ⟨0,(gt_mem_nhds (not_le.mp ha) : Iio (0:ℝ) ∈ 𝓝 x).mono
        (fun _ hy => smoothTransition.zero_of_nonpos (le_of_lt hy))⟩
    exact ⟨1,(lt_mem_nhds (not_le.mp ha) : Ioi (1:ℝ) ∈ 𝓝 x).mono
        (fun _ hy => smoothTransition.one_of_one_le (le_of_lt hy))⟩
  obtain ⟨_,he⟩ := he
  rw [(dflat he).1,(dflat he).2,abs_zero]
  constructor <;> positivity

def strip (c x : ℝ) : ℝ := smoothTransition (c+1-x)+smoothTransition (c+1+x)-1

lemma strip_smooth (c : ℝ) : ContDiff ℝ ∞ (strip c) :=
  ((ramp_c.comp (f := fun x => c+1-x) (by fun_prop)).add
    (ramp_c.comp (f := fun x => c+1+x) (by fun_prop))).sub contDiff_const

lemma strip_one (h : |x| ≤ c) : strip c x = 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [strip,smoothTransition.one_of_one_le (by linarith),smoothTransition.one_of_one_le
    (by linarith)]
  norm_num

lemma strip_zero (hc : 0 ≤ c) (h : c+1 ≤ |x|) : strip c x = 0 := by
  unfold strip
  rcases le_abs.mp h with h|h
  · rw [smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.one_of_one_le (by linarith)];ring
  rw [smoothTransition.one_of_one_le (by linarith),
      smoothTransition.zero_of_nonpos (by linarith)];ring

lemma strip_range (hc : 0 ≤ c) (x : ℝ) : 0 ≤ strip c x ∧ strip c x ≤ 1 := by
  unfold strip
  constructor
  · rcases le_total 0 x with h|h
    · linarith [smoothTransition.one_of_one_le (show 1 ≤ c+1+x by linarith),
        smoothTransition.nonneg (c+1-x)]
    linarith [smoothTransition.one_of_one_le (show 1 ≤ c+1-x by linarith),
      smoothTransition.nonneg (c+1+x)]
  linarith [smoothTransition.le_one (c+1+x),smoothTransition.le_one (c+1-x)]

lemma strip_d (c : ℝ) : deriv (strip c) = fun x =>
    -deriv smoothTransition (c+1-x)+deriv smoothTransition (c+1+x) := by
  ext x
  have h := ((hder ramp_c _).comp x ((hasDerivAt_id' x).const_sub (c+1))).add
    ((hder ramp_c _).comp x ((hasDerivAt_id' x).const_add (c+1)))
  unfold strip
  simpa only [Pi.add_apply,mul_neg_one,mul_one,Function.comp_def] using (h.sub_const 1).deriv

lemma strip_dd (c x : ℝ) : deriv (deriv (strip c)) x =
    deriv (deriv smoothTransition) (c+1-x)+deriv (deriv smoothTransition) (c+1+x) := by
  rw [strip_d]
  have h := ((hder (d_inf ramp_c) _).comp x ((hasDerivAt_id' x).const_sub (c+1))).neg.add
    ((hder (d_inf ramp_c) _).comp x ((hasDerivAt_id' x).const_add (c+1)))
  simpa only [Pi.add_def,Pi.neg_def,mul_neg_one,neg_neg,mul_one,Function.comp_def] using h.deriv

lemma strip_b : ∃ B ≥ 1, ∀ c x, |deriv (strip c) x| ≤ B ∧
    |deriv (deriv (strip c)) x| ≤ B := by
  obtain ⟨B,hB,hu⟩ := ramp_b
  refine ⟨B+B+1,by linarith,fun c x => ?_⟩
  rw [strip_dd,strip_d]
  constructor
  · exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [(hu (c+1-x)).1,(hu (c+1+x)).1])
  exact (abs_add_le _ _).trans (by linarith [(hu (c+1-x)).2,(hu (c+1+x)).2])

def window (p a c x : ℝ) : ℝ := strip c (a*(x-p))

lemma window_smooth (p a c : ℝ) : ContDiff ℝ ∞ (window p a c) :=
  (strip_smooth c).comp (f := fun x => a*(x-p)) (by fun_prop)

lemma window_d (p a c : ℝ) : deriv (window p a c) =
    fun x => deriv (strip c) (a*(x-p)) * a := by
  ext x
  have h := (hder (strip_smooth c) _).comp x (((hasDerivAt_id' x).sub_const p).const_mul a)
  unfold window
  simpa only [Function.comp_def,mul_one] using h.deriv

lemma window_dd (p a c x : ℝ) : deriv (deriv (window p a c)) x =
    deriv (deriv (strip c)) (a*(x-p)) * a^2 := by
  rw [window_d]
  have h := (hder (d_inf (strip_smooth c)) _).comp x (((hasDerivAt_id' x).sub_const p).const_mul a)
  simpa only [Function.comp_def,mul_one,mul_assoc,sq] using (h.mul_const a).deriv

lemma window_flat (h : |a*(x-p)| < c) : deriv (window p a c) x = 0 ∧
    deriv (deriv (window p a c)) x = 0 := by
  refine dflat (v := 1) ?_
  have hA : Continuous (fun x => |a*(x-p)|) := by fun_prop
  filter_upwards [hA.continuousAt.eventually (gt_mem_nhds h)] with u hu
  exact strip_one hu.le

lemma window_b (ha : 0 ≤ a)
    (hb : ∀ c x, |deriv (strip c) x| ≤ B ∧ |deriv (deriv (strip c)) x| ≤ B)
    (p c x : ℝ) :
    |deriv (window p a c) x| ≤ B*a ∧ |deriv (deriv (window p a c)) x| ≤ B*a^2 := by
  rw [window_dd,window_d,abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (sq_nonneg a)]
  exact ⟨mul_le_mul_of_nonneg_right (hb _ _).1 ha,mul_le_mul_of_nonneg_right
    (hb _ _).2 (sq_nonneg _)⟩

lemma window_lip (hb : ∀ c x, |deriv (strip c) x| ≤ B ∧ |deriv (deriv (strip c)) x| ≤ B)
    (c s t : ℝ) : |window 0 1 c s-window 0 1 c t| ≤ B * |s-t| := by
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact (convex_univ).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (window_smooth 0 1 c).differentiable (by simp) x)
    (fun x _ => by simpa only [Real.norm_eq_abs,mul_one] using
      (window_b zero_le_one hb 0 c x).1) (mem_univ t) (mem_univ s)

#print axioms strip_b
#print axioms window_b
end Curtain
end Split509.Weak
