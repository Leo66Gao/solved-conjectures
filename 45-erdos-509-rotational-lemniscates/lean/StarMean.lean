import StarTail
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {E I : Set ℝ} {a s v : ℝ} {g : Field2}

def angular (g : Field2) (x s v θ : ℝ) := g (x+s*cos θ) (v+s*sin θ)
def drift (g : Field2) (E I : Set ℝ) (x s v θ : ℝ) :=
  moved g (x+s*cos θ) E I (s*sin θ) v

lemma circle_xy (x v s θ : ℝ) :
    circleMap (xy x v) s θ = xy (x+s*cos θ) (v+s*sin θ) := by
  apply Complex.ext <;> simp [xy,circleMap,Complex.exp_mul_I]

lemma angular_cont (hg : VerticalGrowth g) (x s : ℝ) :
    Continuous (Function.uncurry (angular g x s)) :=
  hg.cont.comp (show Continuous (fun z : ℝ × ℝ => (x+s*cos z.2,z.1+s*sin z.2)) by fun_prop)

lemma angular_int (hg : VerticalGrowth g) (x s v : ℝ) :
    IntervalIntegrable (angular g x s v) volume (-π) π :=
  ((angular_cont hg x s).comp ((continuous_const (y:=v)).prodMk continuous_id)).intervalIntegrable _ _

lemma angular_avg (f : ℂ → ℝ) (x s v : ℝ) :
    (∫ θ in -π..π, angular (fun a b => f (xy a b)) x s v θ) =
      2*π*circleAverage f (xy x v) s := by
  rw [←ray_average,setIntegral_congr_set Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le (by linarith [pi_pos])]
  simp_rw [circle_xy]
  rfl

lemma angular_single (hg : VerticalGrowth g) (x s v : ℝ) : Continuous (angular g x s v) :=
  (angular_cont hg x s).comp ((continuous_const (y:=v)).prodMk continuous_id)

lemma drift_cont (hg : VerticalGrowth g) (E I : Set ℝ) (x s v : ℝ) :
    Continuous (drift g E I x s v) := by
  have ha : Continuous (angular g x s v) :=
    angular_single hg x s v
  have hb : Continuous (angular G x s v) :=
    angular_single G_growth x s v
  unfold angular at ha hb
  change Continuous (fun θ => drift g E I x s v θ)
  by_cases hv : v ∈ E <;> by_cases hw : v ∈ I <;>
    simp [drift,moved,masked,hv,hw]
  · exact continuous_const
  · exact hb.neg
  · exact ha
  · exact ha.sub hb

lemma drift_pair (hg : VerticalGrowth g) (E I : Set ℝ) (x s v : ℝ) :
    (∫ θ in (0:ℝ)..π, drift g E I x s v θ + drift g E I x s v (-θ)) =
      ∫ θ in -π..π, drift g E I x s v θ := by
  have hc := drift_cont hg E I x s v
  erw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    ((hc.comp continuous_neg).intervalIntegrable _ _),intervalIntegral.integral_comp_neg,
    neg_zero,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)

lemma drift_lower (h : Balanced q r) (hs : 0 < s) (hV : v ∉ I →
    circleAverage slitGreen (xy x v) s = G x v) (E : Set ℝ) :
    2*π*signedLine (profile q r) x E I v ≤ ∫ θ in (0:ℝ)..π,
      drift (profile q r) E I x s v θ + drift (profile q r) E I x s v (-θ) := by
  have hg := profile_growth h.degree h.radius
  have h1 : 2*π*profile q r x v ≤ ∫ θ in -π..π, angular (profile q r) x s v θ := by
    exact (mul_le_mul_of_nonneg_left (green_submean h.radius q (xy x v) hs)
      (by positivity : 0 ≤ 2*π)).trans_eq (angular_avg (green q r) x s v).symm
  have h2 (hv : v ∉ I) : (∫ θ in -π..π, angular G x s v θ) = 2*π*G x v :=
    (angular_avg slitGreen x s v).trans (congrArg (fun w => 2*π*w) (hV hv))
  rw [drift_pair hg]
  by_cases hv : v ∈ E <;> by_cases hw : v ∈ I <;> simp [signedLine,drift,moved,masked,hv,hw]
  all_goals
    try erw [intervalIntegral.integral_sub (angular_int hg x s v) (angular_int G_growth x s v)]
    try rw [intervalIntegral.integral_neg]
    try unfold angular at *
    try linarith [h2 hw]
    try linarith

#print axioms drift_lower

def semis : Measure ℝ := volume.restrict (Ioc (0:ℝ) π)

lemma angular_local {f : ℝ → ℝ} (hf : Continuous f) (hg : VerticalGrowth g) (hE : IsCompact E) (x s : ℝ) :
    Integrable ((Prod.fst ⁻¹' E).indicator
      (fun z : ℝ × ℝ => angular g x s z.1 (f z.2))) (volume.prod semis) := by
  have hc : Continuous (fun z : ℝ × ℝ => angular g x s z.1 (f z.2)) :=
    (angular_cont hg x s).comp (continuous_fst.prodMk (hf.comp continuous_snd))
  have hi := hc.continuousOn.integrableOn_compact
    (μ:= (volume : Measure ℝ).prod volume) (hE.prod (isCompact_Icc (a:=0) (b:=π)))
  have hm : MeasurableSet ((Prod.fst:ℝ×ℝ→ℝ) ⁻¹' E) := hE.measurableSet.preimage measurable_fst
  apply IntegrableOn.integrable_indicator _ hm
  have ht : (volume : Measure ℝ).prod semis = (volume.prod volume).restrict (univ ×ˢ Ioc (0:ℝ) π) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]; rfl
  rw [ht,IntegrableOn, Measure.restrict_restrict hm]
  exact hi.mono_set (fun z hz => ⟨hz.1,hz.2.2.1.le,hz.2.2.2⟩)

lemma Balanced.drift_int (h : Balanced q r) {f : ℝ → ℝ} (hf : Continuous f) (hE : IsCompact E)
    (hI : IsCompact I) (x s : ℝ) :
    Integrable (fun z : ℝ × ℝ => drift (profile q r) E I x s z.1 (f z.2)) (volume.prod semis) := by
  have hg := profile_growth h.degree h.radius
  let A (g : Field2) (z : ℝ × ℝ) := angular g x s z.1 (f z.2)
  have heq : (fun z : ℝ × ℝ => drift (profile q r) E I x s z.1 (f z.2)) =
      A (profile q r) - A G + (Prod.fst ⁻¹' I).indicator (A G) -
        (Prod.fst ⁻¹' E).indicator (A (profile q r)) := by
    funext z
    have hid (S : Set ℝ) (P : ℝ×ℝ→ℝ) :
        S.indicator (fun _ => P z) z.1 = (Prod.fst ⁻¹' S).indicator P z := by
      by_cases ht : z.1 ∈ S
      · rw [indicator_of_mem ht,indicator_of_mem (show z ∈ Prod.fst ⁻¹' S from ht)]
      · rw [indicator_of_notMem ht,indicator_of_notMem (show z ∉ Prod.fst ⁻¹' S from ht)]
    simp only [Pi.sub_apply,Pi.add_apply,← hid]
    rfl
  rw [heq]
  refine Integrable.sub (Integrable.add ?_ (angular_local hf G_growth hI x s)) (angular_local hf hg hE x s)
  obtain ⟨B,hB,hh⟩ := h.base
  have : IsFiniteMeasure semis := ⟨by simp [semis]⟩
  let D := 2+2*s^2
  have hi := (integrable_inv_one_add_sq.const_mul (B*D)).comp_fst semis
  have hc (g : Field2) (ha : VerticalGrowth g) : Continuous (A g) :=
    (angular_cont ha x s).comp (continuous_fst.prodMk (hf.comp continuous_snd))
  apply hi.mono' ((hc _ hg).sub (hc _ G_growth)).aestronglyMeasurable
  filter_upwards with z
  refine (hh (x+s*cos (f z.2)) (z.1+s*sin (f z.2))).trans ?_
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB.le
  have ht : (s*sin (f z.2))^2 ≤ s^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sin_sq_add_cos_sq (f z.2),sq_nonneg (cos (f z.2))])
  unfold D
  nlinarith [sq_nonneg (z.1+2*(s*sin (f z.2))),mul_nonneg (sq_nonneg s)
    (sq_nonneg (z.1+s*sin (f z.2)))]

lemma star_pair_cont (h : Balanced q r) (hs : 0 < s) (hsy : s ≤ y) (a x : ℝ) :
    Continuous (pair (fun X y => Wstar (profile q r) (a+X) y) x y s) := by
  let R := |x|+y+s
  let H := fun z : ℝ × ℝ => Wstar (profile q r) (a+z.1) z.2
  have hc : ContinuousOn H (Icc (-R,0) (R,R)) := star_cont h.degree h.radius h.W_cont a R
  have hu (u : ℝ → ℝ) (hu : Continuous u) (hb : ∀ t, |u t| ≤ s) :
      Continuous (fun t => H (x+s*cos t,y+u t)) := by
    refine hc.comp_continuous (f:=fun t => (x+s*cos t,y+u t)) (by fun_prop) ?_
    intro t
    have hh := abs_le.mp (hb t)
    have h1 := mul_le_mul_of_nonneg_left (cos_le_one t) hs.le
    have h2 := mul_le_mul_of_nonneg_left (neg_one_le_cos t) hs.le
    unfold R
    exact ⟨⟨by linarith [neg_le_abs x],by linarith⟩,by linarith [le_abs_self x],by linarith [abs_nonneg x]⟩
  have hb (t : ℝ) : |s*sin t| ≤ s := by
    rw [abs_mul,abs_of_pos hs];exact mul_le_of_le_one_right hs.le (abs_sin_le_one _)
  have he := (hu (fun t => s*sin t) (by fun_prop) hb).add
    (hu (fun t => -(s*sin t)) (by fun_prop) (by simpa using hb))
  unfold pair
  simp only [sub_eq_add_neg]
  exact he

set_option maxHeartbeats 600000 in
theorem Balanced.star_mean (h : Balanced q r) (a : ℝ) :
    Submean (fun X y => Wstar (profile q r) (a+X) y) := by
  intro x y hy δ hδ
  obtain ⟨E,z,d,hE,hlen,hd,hI,ho⟩ := star_optimal h.degree h.radius (a+x) hy
  obtain ⟨s,hs,hb⟩ := exists_between (lt_min hδ (lt_min hd hy))
  obtain ⟨hsδ,hsd,hsy⟩ := show s < δ ∧ s < d ∧ s < y by simpa [lt_min_iff] using hb
  have hc := (star_pair_cont h hs hsy.le a x).intervalIntegrable (μ := volume) 0 π
  refine ⟨s,hs,hsδ,hc,?_⟩
  have ht := signed_integral (prof_cont h.radius q (a+x)) (h.integrable (a+x)) hE
    (isCompact_Icc (a:=-y) (b:=y))
  let D := drift (profile q r) E (Icc (-y) y) (a+x) s
  refine paired_submean (fun X y => Wstar (profile q r) (a+X) y) x y s (signedLine (profile q r) (a+x) E (Icc (-y) y)) (fun v θ => D v θ + D v (-θ)) ht.1
    (ho.trans ht.2.symm) ?_ ?_ ?_ hc
  · exact (h.drift_int continuous_id hE isCompact_Icc (a+x) s).add
      (h.drift_int continuous_neg hE isCompact_Icc (a+x) s)
  · intro v
    refine drift_lower (I:=Icc (-y) y) (x:=a+x) (v:=v) h hs ?_ E
    intro hv
    exact slit_mean (by
      rw [xy_im,abs_of_pos hs]; exact hsy.trans (lt_of_not_ge (fun ht => hv (abs_le.mp ht))))
  · intro θ hθ
    have he := mul_nonneg hs.le (sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2)
    have hu := mul_le_of_le_one_right hs.le (sin_le_one θ)
    simp only [D,drift,cos_neg,sin_neg,mul_neg,pair,←add_assoc]
    exact angle_bound (a:=z) h.degree h.radius (h.integrable _) hE hlen
      (Subset.trans (Icc_subset_Icc (by linarith) (by linarith)) hI) he (hu.trans hsy.le)
#print axioms Balanced.star_mean
end Split509
