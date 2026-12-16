import Transplant
import Star
import Comparison

open Set Metric Filter Topology MeasureTheory Bornology Polynomial
noncomputable section
namespace Split509

def profile (q : ℂ[X]) (r x y : ℝ) := green q r (xy x y)
def W (g : ℝ → ℝ → ℝ) (x : ℝ) := ∫ y, g x y - G x y
def deficit (g : ℝ → ℝ → ℝ) (p x : ℝ) := W g p - W g x

def starValues (g : ℝ → ℝ → ℝ) (x y : ℝ) : Set ℝ :=
  {v | ∃ E : Set ℝ, MeasurableSet E ∧ IsBounded E ∧ volume.real E = 2*y ∧
    v = W g x + (∫ t in Icc (-y) y, G x t) - ∫ t in E, g x t}

def Wstar (g : ℝ → ℝ → ℝ) (x y : ℝ) := sSup (starValues g x y)

variable {q : ℂ[X]} {r x y p : ℝ} {g : ℝ → ℝ → ℝ}

lemma xy_cont (x : ℝ) : Continuous (xy x) := by unfold xy; fun_prop

lemma G_cont (x : ℝ) : Continuous (G x) := slit_continuous.comp (xy_cont x)

lemma prof_cont (hr : 0 < r) (q : ℂ[X]) (x : ℝ) :
    Continuous (profile q r x) := (green_continuous q hr).comp (xy_cont x)

lemma prof_nn (hn : q.natDegree ≠ 0) (hr : 0 < r) (x y : ℝ) :
    0 ≤ profile q r x y := by
  by_cases h : xy x y ∈ body q r
  · exact (green_zero h).ge
  · exact (green_pos hn hr h).le

lemma compact_low (hn : q.natDegree ≠ 0) (hr : 0 < r) (x u : ℝ) :
    IsCompact {y | profile q r x y ≤ u} := by
  refine isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le (prof_cont hr q x) continuous_const,?_⟩
  have ht : Tendsto (xy x) (cobounded ℝ) (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    apply tendsto_atTop_mono _ tendsto_norm_cobounded_atTop
    intro w
    simpa using Complex.abs_im_le_norm (xy x w)
  have he := q.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn))
    (tendsto_norm_atTop_iff_cobounded.mpr ht)
  have ha := tendsto_atTop_mono
    (fun y => le_max_right (r^q.natDegree) ‖q.eval (xy x y)‖) he
  have hp : 0 < (q.natDegree : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hd : Tendsto (profile q r x) (cobounded ℝ) atTop := by
    unfold profile green
    simp only [sub_eq_add_neg]
    exact Tendsto.const_mul_atTop (inv_pos.mpr hp)
      ((Real.tendsto_log_atTop.comp ha).atTop_add tendsto_const_nhds)
  rw [isBounded_def]
  exact (hd.eventually (eventually_gt_atTop u)).mono fun _ h => not_le.mpr h

theorem star_trial (hn : q.natDegree ≠ 0) (hr : 0 < r)
    {E : Set ℝ} (he : IsCompact E) (hlen : volume.real E = 2*y) (x : ℝ) :
    W (profile q r) x + (∫ t in Icc (-y) y, G x t) - (∫ t in E, profile q r x t)
    ≤ Wstar (profile q r) x y := by
  apply le_csSup _ (show _ ∈ starValues (profile q r) x y from
    ⟨E,he.measurableSet,he.isBounded,hlen,rfl⟩)
  refine ⟨W (profile q r) x + (∫ t in Icc (-y) y, G x t),?_⟩
  rintro _ ⟨S,_,_,_,rfl⟩
  exact sub_le_self _ (integral_nonneg (fun t => prof_nn hn hr x t))

theorem star_base (hn : q.natDegree ≠ 0) (hr : 0 < r) (x : ℝ) :
    Wstar (profile q r) x 0 = W (profile q r) x := by
  have h := star_trial hn hr (E := ∅) isCompact_empty (y := 0) (by simp) x
  simp at h
  refine le_antisymm (csSup_le ?_ ?_) h
  · exact ⟨_, ∅,MeasurableSet.empty,by simp,by simp,rfl⟩
  · rintro _ ⟨S,_,_,_,rfl⟩
    have hh : 0 ≤ ∫ t in S, profile q r x t :=
      integral_nonneg fun t => prof_nn hn hr x t
    simpa using sub_le_self (W (profile q r) x) hh

/-- All the remaining star hypotheses refer to the actual supremum (3).
    'tail' only asks for arbitrarily large rectangles with small boundary data. -/
structure StarInput (g : ℝ → ℝ → ℝ) (p : ℝ) : Prop where
  positive : 0 < W g p
  maximum : ∀ x, W g x ≤ W g p
  integrable : ∀ x, Integrable (fun y => g x y - G x y)
  mean : ∀ a, Submean (fun X y => Wstar g (a+X) y)
  cont : ∀ a R : ℝ, ContinuousOn (fun z : ℝ × ℝ => Wstar g (a+z.1) z.2)
    (Icc (-R,0) (R,R))
  tail : ∀ a L : ℝ, ∃ R : ℝ, 0 < R ∧ L ≤ R ∧
    ∀ x y, -R ≤ x → x ≤ R → 0 ≤ y → y ≤ R →
      (x = -R ∨ x = R ∨ y = R) → Wstar g (a+x) y ≤ W g p / 2

theorem star_deficit (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (h : StarInput (profile q r) p) (a L : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → t ≤ L →
      Wstar (profile q r) a t + c*(t+2*t^2) ≤ W (profile q r) p := by
  obtain ⟨R,hR,hl,ho⟩ := h.tail a L
  let c := (W (profile q r) p / 2)/(R+2*R^2)
  have hp := h.positive
  have hc : 0 < c := by unfold c; positivity
  have he : c*(R+2*R^2) ≤ W (profile q r) p/2 := by
    unfold c
    rw [div_mul_cancel₀ _ (by positivity)]
  refine ⟨c,hc,?_⟩
  intro t ht ht'
  have hh := rectangle (h.mean a) hc hR (h.cont a R)
    (fun x => (star_base hn hr (a+x)).le.trans (h.maximum _)) ho he ht (ht'.trans hl)
  simpa only [add_zero] using hh

theorem star_bound (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (h : StarInput (profile q r) p) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    Wstar (profile q r) x y ≤ W (profile q r) p := by
  obtain ⟨c,hc,hd⟩ := star_deficit hn hr h x y
  exact le_trans (le_add_of_nonneg_right (by positivity)) (hd y hy le_rfl)

theorem gap (hn : q.natDegree ≠ 0) (hr : 0 < r) (h : StarInput (profile q r) p)
    (v : ℝ) : xy p v ∉ body q r := by
  intro hv
  obtain ⟨c,hc,hd⟩ := star_deficit hn hr h p 1
  obtain ⟨δ,hδ,he⟩ := (Metric.continuousAt_iff (a := v)).mp
    (prof_cont hr q p).continuousAt (c/4) (by positivity)

  let t := min 1 (δ/2)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < δ := (min_le_right _ _).trans_lt (by linarith)
  have hlen : volume.real (Icc (v-t) (v+t)) = 2*t := by
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have hs := star_trial hn hr isCompact_Icc hlen p
  have hu : (∫ w in Icc (v-t) (v+t), profile q r p w) ≤
      ∫ _w in Icc (v-t) (v+t), c/4 := by
    apply setIntegral_mono_on ((prof_cont hr q p).continuousOn.integrableOn_compact
      isCompact_Icc) (integrableOn_const (isCompact_Icc.measure_ne_top)) measurableSet_Icc
    intro w hw
    have hw' : dist w v < δ := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hw.1,hw.2]
    have hw'' := he hw'
    rw [Real.dist_eq,show profile q r p v = 0 from green_zero hv,sub_zero] at hw''
    exact (le_abs_self _).trans hw''.le
  rw [setIntegral_const,hlen,smul_eq_mul] at hu
  have hg : 0 ≤ ∫ w in Icc (-t) t, G p w := integral_nonneg fun _ => G_nonneg _ _
  linarith [hd t ht.le (min_le_left _ _),mul_pos hc ht,mul_pos hc (sq_pos_of_pos ht)]


lemma hinge_abs (g : ℝ → ℝ → ℝ) (x y u : ℝ) :
    |hinge g G x y u| ≤ |g x y - G x y| := by
  unfold hinge
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]

theorem hinge_prod {κ : Measure ℝ} [IsFiniteMeasure κ] (hr : 0 < r)
    (h : StarInput (profile q r) p) (x : ℝ) :
    Integrable (Function.uncurry (hinge (profile q r) G x)) (volume.prod κ) := by
  refine ((h.integrable x).norm.comp_fst κ).mono' ?_ (Eventually.of_forall ?_)
  · have hc : Continuous (Function.uncurry (hinge (profile q r) G x)) := by
      unfold Function.uncurry hinge
      have := prof_cont hr q x
      have := G_cont x
      fun_prop
    exact hc.aestronglyMeasurable
  · intro z
    exact hinge_abs _ _ _ _

/-- Derivation of (5). The compact sublevel works also when the threshold
    level has positive measure. We only integrate the difference of hinges. -/
theorem hinge_bound (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (h : StarInput (profile q r) p) (x u : ℝ) :
    (∫ y, hinge (profile q r) G x y u) ≤ deficit (profile q r) p x := by
  let g := profile q r
  let E := {t | g x t ≤ u}
  let y := volume.real E / 2
  let I := Icc (-y) y
  have he : IsCompact E := compact_low hn hr x u
  have hi : IsCompact I := isCompact_Icc
  have hy : 0 ≤ y := div_nonneg measureReal_nonneg (by norm_num)
  have hlen : volume.real E = 2*y := by unfold y; ring
  have hlen' : volume.real I = 2*y := by
    unfold I
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have hstar := (star_trial hn hr he hlen x).trans (star_bound hn hr h x hy)
  have hc : Continuous (g x) := prof_cont hr q x
  have hG := G_cont x
  have hint : Integrable (fun t => hinge g G x t u) := by
    refine (h.integrable x).norm.mono' ?_ (Eventually.of_forall fun _ => hinge_abs _ _ _ _)
    have hc' : Continuous (fun t => hinge g G x t u) := by unfold hinge; fun_prop
    exact hc'.aestronglyMeasurable
  have he' : IntegrableOn (g x) E := hc.continuousOn.integrableOn_compact he
  have hi' : IntegrableOn (G x) I := hG.continuousOn.integrableOn_compact hi
  have heu : IntegrableOn (fun _ => u) E := integrableOn_const he.measure_ne_top
  have hiu : IntegrableOn (fun _ => u) I := integrableOn_const hi.measure_ne_top
  have hm : (∫ t, hinge g G x t u) ≤
      ∫ t, E.indicator (fun v => u-g x v) t - I.indicator (fun v => u-G x v) t := by
    apply integral_mono hint (((heu.sub he').integrable_indicator he.measurableSet).sub
      ((hiu.sub hi').integrable_indicator hi.measurableSet))
    intro t
    change hinge g G x t u ≤ E.indicator (fun v => u-g x v) t - I.indicator (fun v => u-G x v) t
    unfold hinge
    apply sub_le_sub
    · by_cases ht : t ∈ E
      · rw [indicator_of_mem ht,max_eq_left (sub_nonneg.mpr (show g x t ≤ u from ht))]
      · rw [indicator_of_notMem ht,max_eq_right (sub_nonpos.mpr
          (le_of_not_ge (show ¬ g x t ≤ u from ht)))]
    · by_cases ht : t ∈ I
      · rw [indicator_of_mem ht]; exact le_max_left _ _
      · rw [indicator_of_notMem ht]; exact le_max_right _ _
  erw [integral_sub ((heu.sub he').integrable_indicator he.measurableSet)
        ((hiu.sub hi').integrable_indicator hi.measurableSet),
      integral_indicator he.measurableSet,integral_indicator hi.measurableSet,
      integral_sub heu he',integral_sub hiu hi',setIntegral_const,setIntegral_const,
      hlen,hlen'] at hm
  change W g x + (∫ t in I, G x t) - (∫ t in E, g x t) ≤ W g p at hstar
  change (∫ t, hinge g G x t u) ≤ W g p - W g x
  linarith

end Split509
