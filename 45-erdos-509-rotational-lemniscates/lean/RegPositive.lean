import RegGrid
/-!
Rectangular divergence theorem for the two confocal charts.
-/
open Set Real Filter Topology MeasureTheory Metric
open scoped ContDiff
noncomputable section
namespace Split509.Chart
open Weak
variable {p x s u : ℝ} {f φ : Test}

lemma ne_ae (c : ℝ) : ∀ᵐ t : ℝ, t ≠ c := by simp [ae_iff]

lemma strictly_pos : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ici 0), 0 < s := by
  filter_upwards [ae_restrict_mem measurableSet_Ici,ae_restrict_of_ae (ne_ae 0)] with s h h'
  exact lt_of_le_of_ne h (Ne.symm h')

lemma upper_pos : ∀ᵐ z ∂upperVolume, 0 < z.2 :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).mpr
    (Eventually.of_forall fun _ => strictly_pos)

lemma along_vanish (hk : HasCompactSupport φ)
    (hi : IntegrableOn (fun s => sa φ f (u,s)) (Ici 0))
    (hd : ∀ s ∈ Ici (0:ℝ), ContDiffAt ℝ 1 (along f φ) (u,s))
    (h₀ : fluxS f φ (grid (u,0)) = 0) : (∫ s in Ici 0, sa φ f (u,s)) = 0 := by
  rw [integral_Ici_eq_integral_Ioi]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (f':=fun t => sa φ f (u,t))
    (fun s hs => ds_vertical ((hd s hs).differentiableAt one_ne_zero))
    (hi.mono_set Ioi_subset_Ici_self) (compact_limits (slice_s (along_compact hk f) u)).2
  simpa only [along,h₀,mul_zero,sub_zero] using h

lemma sa_zero (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hp0 : (p,0) ∉ tsupport φ) (he : ∀ x, ds φ (x,0)=0) :
    (∫ z, cell p (sa φ) z ∂upperVolume) = 0 := by
  have hi := sa_int hp hp' hf hk hp0
  rw [integral_prod _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hi.prod_right_ae,ne_ae 1,ne_ae (-1),ne_ae (p / 2)] with u h hu₁ hu₂ hu₃
  have hneq : |u| ≠ 1 := by rw [ne_eq,abs_eq (by norm_num : (0:ℝ) ≤ 1)];tauto
  by_cases hu : |u| ≤ 1
  · simp only [cell,if_pos hu] at h ⊢
    have hx : |u * width 0| < 2 := by simp [width,abs_mul];linarith [lt_of_le_of_ne hu hneq]
    have hn : u * width 0 ≠ p := by simp [width];exact fun h' => hu₃ (by linarith)
    refine along_vanish hk h ?_ (bottom_high hp hp' hx hn hf.contDiffAt (he _))
    exact fun s hs => along_smooth
      ((high_smooth hp hp' (grid_upper hu hs) (by
        by_cases h : s = 0
        · exact .inl (by rw [h];exact hn)
        · exact .inr h)).of_le le_top) hf.contDiffAt
  · simp only [cell,if_neg hu] at h ⊢
    have hx : 2 < |u * width 0| := by simp [width,abs_mul];linarith [not_le.mp hu]
    refine along_vanish hk h ?_ (bottom_low hp hp' hx hf.contDiffAt (he _))
    exact fun _ _ => along_smooth (smooth_low_grid hp hp' (not_le.mp hu).le) hf.contDiffAt

lemma integral_three {a c d : ℝ → ℝ} (hi : Integrable d)
    (hl : HasCompactSupport c)
    (hc : ∀ t, 1 ≤ |t| → ContinuousAt c t)
    (hac : ∀ t, |t| ≤ 1 → HasDerivAt a (d t) t)
    (hcc : ∀ t, 1 < |t| → HasDerivAt c (d t) t) :
    (∫ t, d t) = c (-1) - a (-1) + a 1 - c 1 := by
  obtain ⟨hl,hr⟩ := compact_limits hl
  have h₁ := integral_Iic_of_hasDerivAt_of_tendsto (a := -1) (f':=d)
    (hc _ (by norm_num)).continuousWithinAt
    (fun t ht => hcc t (lt_abs.mpr (.inr (by change t < -1 at ht;linarith)))) hi.integrableOn hl
  have h₂ := integral_Ioi_of_hasDerivAt_of_tendsto (a := 1) (f':=d)
    (hc _ (by norm_num)).continuousWithinAt
    (fun t ht => hcc t (lt_abs.mpr (.inl ht))) hi.integrableOn hr
  have hle : (-1:ℝ) ≤ 1 := by norm_num
  have h₃ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=a) (f':=d) hle
    (fun t ht => (hac t (abs_le.mpr ht)).continuousAt.continuousWithinAt)
    (fun t ht => hac t (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)) hi.intervalIntegrable
  rw [intervalIntegral.integral_of_le hle] at h₃
  rw [← intervalIntegral.integral_Iic_add_Ioi (b:=1) hi.integrableOn hi.integrableOn,
    ← Iic_union_Ioc_eq_Iic hle,setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hi.integrableOn hi.integrableOn,h₁,h₂,h₃]
  ring

lemma across_int_nonneg (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hn : ∀ z, 0 ≤ φ z) (hs : 0 < s)
    (hi : Integrable (fun u => cell p (xa φ) (u,s))) :
    0 ≤ ∫ u, cell p (xa φ) (u,s) := by
  have hl (u : ℝ) (hu : 1 ≤ |u|) := dx_horizontal
    ((across_smooth (z:=(u,s)) (smooth_low_grid hp hp' hu)
      hf.contDiffAt).differentiableAt one_ne_zero)
  have he := integral_three (a := fun u => across (high p) φ (u,s)) hi
    (slice_x (across_compact hk (low p)) s) (fun u hu => (hl u hu).continuousAt)
    (fun u hu => by
      simp only [cell,if_pos hu,xa]
      exact dx_horizontal ((across_smooth
        ((high_smooth hp hp' (grid_upper hu hs.le) (.inr hs.ne')).of_le le_top)
        hf.contDiffAt).differentiableAt one_ne_zero))
    (fun u hu => by simp only [cell,if_neg hu.not_ge,xa];exact hl u hu.le)
  rw [he]
  have h₁ := grid_jump hp hp' (u:=-1) (by norm_num) hs hf.contDiffAt
  have h₂ := grid_jump hp hp' (u:=1) (by norm_num) hs hf.contDiffAt
  have h₃ : 0 ≤ normal (high p) φ (grid (-1,s)) - normal (low p) φ (grid (-1,s)) := by
    rw [h₁,neg_one_mul,neg_neg]
    exact mul_nonneg (mul_nonneg (width_pos _).le (sq_nonneg _)) (hn _)
  have h₄ : normal (high p) φ (grid (1,s)) - normal (low p) φ (grid (1,s)) ≤ 0 := by
    rw [h₂,one_mul,neg_mul,neg_mul,neg_nonpos]
    exact mul_nonneg (mul_nonneg (width_pos _).le (sq_nonneg _)) (hn _)
  unfold across
  linarith

theorem xa_nonneg (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hp0 : (p,0) ∉ tsupport φ) (hn : ∀ z, 0 ≤ φ z) :
    0 ≤ ∫ z, cell p (xa φ) z ∂upperVolume := by
  have hi := xa_int hp hp' hf hk hp0
  rw [integral_prod _ hi,integral_integral_swap (f:=fun u s=>cell p (xa φ) (u,s)) hi]
  apply integral_nonneg_of_ae
  filter_upwards [hi.prod_left_ae,strictly_pos] with s hI hs
  exact across_int_nonneg hp hp' hf hk hn hs hI

lemma cell_le (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hn : ∀ z, 0 ≤ φ z) (u : ℝ) (hs : 0 < s) :
    cell p (xa φ) (u,s) + cell p (sa φ) (u,s) ≤ cell p (scaled φ) (u,s) := by
  have hh (f : Test) (h : ContDiffAt ℝ 3 f (grid (u,s))) (hd : 0 ≤ density f (grid (u,s))) :
      xa φ f (u,s) + sa φ f (u,s) ≤ scaled φ f (u,s) := by
    rw [xa,sa,grid_div h hf.contDiffAt]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hd (hn _))) (width_pos _).le
  by_cases hu : |u| ≤ 1
  · simp only [cell,if_pos hu]
    exact hh _ ((high_smooth hp hp' (grid_upper hu hs.le) (.inr hs.ne')).of_le le_top)
      (high_nonneg hp hp' (grid_upper hu hs.le) hs)
  · simp only [cell,if_neg hu]
    exact hh _ (smooth_low_grid hp hp' (not_le.mp hu).le)
      (low_nonneg hp hp' (grid_outer (not_le.mp hu).le) s)

theorem scaled_nonneg (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hp0 : (p,0) ∉ tsupport φ) (hn : ∀ z, 0 ≤ φ z)
    (he : ∀ x, ds φ (x,0)=0) : 0 ≤ ∫ z, cell p (scaled φ) z ∂upperVolume := by
  have hx := xa_int hp hp' hf hk hp0
  have hs := sa_int hp hp' hf hk hp0
  refine le_trans ?_ (integral_mono_ae (hx.add hs) (scaled_int hp hp' hf hk hp0) ?_)
  · rw [integral_add' hx hs, sa_zero hp hp' hf hk hp0 he,add_zero]
    exact xa_nonneg hp hp' hf hk hp0 hn
  · filter_upwards [upper_pos] with z hz
    exact cell_le hp hp' hf hn z.1 hz

lemma action_int (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hp0 : (p,0) ∉ tsupport φ) :
    Integrable (fun z => action (branch p z) φ z) upperVolume := by
  obtain ⟨C,_,hb⟩ := coeff_bound hp hp' hk.isCompact hp0
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport φ) ?_
    (fun z h => action_zero (notMem_tsupport_iff_eventuallyEq.mp h) _)
  let μ := upperVolume.restrict (tsupport φ)
  have hc : ∀ᵐ z ∂μ, ‖A p z‖ ≤ C ∧ ‖L p z‖ ≤ C ∧ ‖M p z‖ ≤ C := by
    filter_upwards [ae_restrict_mem hk.isCompact.measurableSet,
       ae_restrict_of_ae upper_pos] with z hz hs
    exact hb z hz hs.le
  have h₁ : Integrable (ds (ds φ)) μ := Continuous.integrable_of_hasCompactSupport
    (continuous_iff_continuousAt.mpr fun _ =>
      (ds_smooth (n:=0) ((ds_one hf.contDiffAt).of_le (by norm_num))).continuousAt)
    (compact_ds (compact_ds hk))
  have h₂ : Integrable (dx (ds φ)) μ := Continuous.integrable_of_hasCompactSupport
    (continuous_iff_continuousAt.mpr fun _ =>
      (dx_smooth (n:=0) ((ds_one hf.contDiffAt).of_le (by norm_num))).continuousAt)
    (compact_dx (compact_ds hk))
  have h₃ : Integrable (dx (dx φ)) μ := Continuous.integrable_of_hasCompactSupport
    (continuous_iff_continuousAt.mpr fun _ =>
      (dx_smooth (n:=0) ((dx_one hf.contDiffAt).of_le (by norm_num))).continuousAt)
    (compact_dx (compact_dx hk))
  exact ((h₁.bdd_mul (measurable_A p).aestronglyMeasurable (hc.mono fun _ h => h.1)).sub
    (h₂.bdd_mul (measurable_L p).aestronglyMeasurable (hc.mono fun _ h => h.2.1))).add
    (h₃.bdd_mul (measurable_M p).aestronglyMeasurable (hc.mono fun _ h => h.2.2))

lemma scaled_eq (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hp0 : (p,0) ∉ tsupport φ) :
    (∫ z, cell p (scaled φ) z ∂upperVolume) =
      ∫ z, action (branch p z) φ z ∂upperVolume := by
  have hi := scaled_int hp hp' hf hk hp0
  have ha := action_int hp hp' hf hk hp0
  rw [integral_prod _ hi,integral_integral_swap (f:=fun u s=>cell p (scaled φ) (u,s)) hi,
    integral_prod _ ha,integral_integral_swap (f:=fun x s=>action (branch p (x,s)) φ (x,s)) ha]
  apply integral_congr_ae
  filter_upwards [strictly_pos] with s hs
  simp_rw [branch_cell p φ _ hs.le, grid]
  rw [integral_const_mul,
    Measure.integral_comp_mul_right (fun x => action (branch p (x,s)) φ (x,s)) (width s),
    abs_of_pos (inv_pos.mpr (width_pos _)),smul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ (width_pos s).ne',one_mul]

/-- Distributional nonnegativity of the *actual* graph tensor, including the
singular part on both seams and zero boundary flux under even testing. -/
theorem positive (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hp0 : (p,0) ∉ tsupport φ) (hn : ∀ z, 0 ≤ φ z)
    (he : ∀ x, ds φ (x,0)=0) :
    0 ≤ ∫ z, (A p z * ds (ds φ) z - L p z * dx (ds φ) z + M p z * dx (dx φ) z) ∂upperVolume := by
  have h := scaled_nonneg hp hp' hf hk hp0 hn he
  rw [scaled_eq hp hp' hf hk hp0] at h
  exact h

#print axioms positive
end Split509.Chart
