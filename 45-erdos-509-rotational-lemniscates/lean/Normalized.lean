import Chord
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}

lemma Balanced.dev_bound (h : Balanced q r) (hs : 0 < s) {ε : ℝ}
    (ht : ∀ v θ : ℝ, |v| ≤ s → G (x+s*cos θ) (v+s*sin θ) ≤ ε) :
    π*W (profile q r) x - 2*π*s*ε ≤ projectedAvg (W (profile q r)) x s := by
  let c := -(2*π*ε)
  have he : (∫ v, (Icc (-s) s).indicator (fun _ => c) v) ≤ ∫ v, dev q r x s v := by
    have hc : IntegrableOn (fun _ => c) (Icc (-s) s) := integrableOn_const measure_Icc_lt_top.ne
    refine integral_mono (hc.integrable_indicator measurableSet_Icc) (h.dev_int x s).1 ?_
    intro v
    by_cases hv : v ∈ Icc (-s) s
    · rw [indicator_of_mem hv]
      have h1 : 2*π*profile q r x v ≤ ∫ θ in -π..π, angular (profile q r) x s v θ :=
        (mul_le_mul_of_nonneg_left (green_submean h.radius q (xy x v) hs)
          (by positivity : 0 ≤ 2*π)).trans_eq (angular_avg (green q r) x s v).symm
      have h2 : (∫ θ in -π..π, angular G x s v θ) ≤ ∫ _ in -π..π, ε :=
        intervalIntegral.integral_mono_on (by linarith [pi_pos]) (angular_int G_growth x s v)
          intervalIntegrable_const (fun θ _ => ht v θ (abs_le.mpr hv))
      rw [intervalIntegral.integral_const,smul_eq_mul] at h2
      unfold c dev
      linarith [mul_nonneg pi_pos.le (G_nonneg x v)]
    · rw [indicator_of_notMem hv]
      apply h.dev_nn hs
      exact slit_mean (by
        rw [abs_of_pos hs,xy_im];exact lt_of_not_ge (fun hh => hv (abs_le.mp hh)))
  rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
    volume_real_Icc_of_le (by linarith),(h.dev_int x s).2] at he
  unfold c at he
  linarith

lemma Balanced.exclude_right (h : Balanced q r) (hm : ∀ x, W (profile q r) x ≤ W (profile q r) p)
    (hp : 0 < W (profile q r) p) : p < 2 := by
  let w := W (profile q r)
  by_contra! h'
  have ht : Tendsto w atTop (𝓝 0) := h.W_zero.mono_left IsOrderBornology.atTop_le_cobounded
  obtain ⟨u,hu,hu'⟩ := ((ht.eventually (gt_mem_nhds hp)).and (eventually_gt_atTop p)).exists
  let c := (w p - w u)/(u-p)
  have hc : 0 < c := div_pos (sub_pos.mpr hu) (by linarith)
  have he : c*(u-p) = w p - w u := div_mul_cancel₀ _ (by linarith)
  obtain ⟨δ,hδ,hb⟩ : ∃ δ > 0, ∀ s, 0 < s → s < δ →
      π*w p - 2*π*s*(c/16) ≤ projectedAvg w p s := by
    rcases h'.eq_or_lt with he|hl
    · subst p
      have h0 : slitGreen 2 = 0 := (slit_zero _).mpr (by norm_num [slit])
      obtain ⟨b,hb,hb'⟩ := Metric.continuousAt_iff.mp
        (slit_continuous.continuousAt (x:=(2:ℂ))) (c/16) (by positivity)
      refine ⟨b/2,by positivity,?_⟩
      intro s hs hs'
      apply h.dev_bound hs
      intro v θ hv
      have hd : dist (circleMap (xy 2 v) s θ) 2 < b := by
        have h1 : dist (circleMap (xy 2 v) s θ) (xy 2 v) = s :=
          (circleMap_mem_sphere _ hs.le θ)
        have h2 : dist (xy 2 v) 2 = |v| := by
          rw [dist_eq_norm,xy,show (↑(2:ℝ) : ℂ) = 2 by norm_num,add_comm,add_sub_cancel_right,
            norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
        exact (dist_triangle _ (xy 2 v) _).trans_lt (by linarith)
      have := hb' hd
      rw [circle_xy,h0,dist_zero_right,Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this.le
    · refine ⟨p-2,by linarith,?_⟩
      intro s hs hδ
      exact (sub_le_self _ (by positivity)).trans (h.outer_subavg hs (by linarith))
  obtain ⟨s,hs,hb'⟩ := exists_between (lt_min hδ (sub_pos.mpr hu'))
  have hs' := (lt_min_iff.mp hb').2
  have hh := projected_quad h.W_cont p s (w p) (-c*s/2) (-c*s/2) (by
    intro t ht
    have ht' := abs_le.mp ht
    change w (p+s*t) ≤ _
    rcases le_total t 0 with hx|hx
    · have h1 : w (p+s*t) ≤ w p := hm _
      have h2 : t+t^2 ≤ 0 := by nlinarith [ht'.1]
      linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hc hs).le h2]
    · have h1 : p+s*t ∈ Icc p u := ⟨by nlinarith,by nlinarith [ht'.2]⟩
      have h2 : w (p+s*t) ≤ (w p+c*p) + (-c)*(p+s*t) :=
        h.outer_chord h' h1 (by change w p ≤ _;linarith) (by change w u ≤ _;linarith)
      have h3 : t^2 ≤ t := by nlinarith [ht'.2]
      linarith [mul_le_mul_of_nonneg_left h3 (mul_pos hc hs).le])
  change projectedAvg w p s ≤ _ at hh
  linarith [hb s hs (lt_min_iff.mp hb').1,mul_pos (mul_pos pi_pos hc) hs]

lemma Balanced.star (h : Balanced q r) (hp : 0 < W (profile q r) p)
    (hm : ∀ x, W (profile q r) x ≤ W (profile q r) p) : StarInput (profile q r) p where
  positive := hp
  maximum := hm
  integrable := h.integrable
  mean := h.star_mean
  cont := star_cont h.degree h.radius h.W_cont
  tail := h.star_tail hp

theorem Balanced.star_exists (h : Balanced q r) {z : ℂ} (hz : z ∈ body q r) (hx : 2 < z.re) :
    ∃ p < 2, StarInput (profile q r) p := by
  obtain ⟨x,hx⟩ := h.W_positive hz hx
  let w := W (profile q r)
  have hc : IsCompact {t | w x ≤ w t} := by
    refine isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le continuous_const h.W_cont,?_⟩
    rw [isBounded_def]
    exact (h.W_zero.eventually (gt_mem_nhds hx)).mono (fun t ht => not_le.mpr ht)
  obtain ⟨p,hp,hm⟩ := hc.exists_isMaxOn ⟨x,(le_refl (w x))⟩ h.W_cont.continuousOn
  have hh (t : ℝ) : w t ≤ w p := by
    rcases le_total (w x) (w t) with h|h
    · exact hm (show t ∈ {t | w x ≤ w t} from h)
    · exact h.trans hp
  exact ⟨p,h.exclude_right hh (hx.trans_le hp),h.star (hx.trans_le hp) hh⟩

lemma pulled_reflect (q : ℂ[X]) (o w : ℂ) (r x : ℝ) :
    W (profile (pulled q o (-w)) r) x = W (profile (pulled q o w) r) (-x) := by
  have he (v : ℝ) : xy (-x) (-v) = -xy x v := by
    apply Complex.ext <;> simp
  unfold W
  conv_rhs => rw [←integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with v
  have hg : G (-x) (-v) = G x v := by
    rw [G,G,he,slitGreen,slitGreen,major,major,
      show -xy x v+2 = -(xy x v-2) by ring, show -xy x v-2 = -(xy x v+2) by ring,
      norm_neg,norm_neg,add_comm]
  rw [hg,profile,profile,green,green,he]
  by_cases hw : w = 0
  · simp [hw,pulled]
  · rw [pulled_degree hw,pulled_degree (neg_ne_zero.mpr hw)]
    simp [pulled,eval_comp]

theorem normalized_split (hm : q.Monic) (hn : q.natDegree ≠ 0) (hr : 0 < r) :
    (∃ o, body q r ⊆ closedBall o (2*r)) ∨
    ∃ (o w : ℂ) (p : ℝ), ‖w‖ = r ∧ -2 < p ∧ p < 2 ∧
      Balanced (pulled q o w) r ∧ Balanced (pulled q o (-w)) r ∧
      StarInput (profile (pulled q o w) r) p ∧ StarInput (profile (pulled q o (-w)) r) (-p) := by
  let o := centroid q
  by_cases hc : body q r ⊆ closedBall o (2*r)
  · exact Or.inl ⟨o,hc⟩
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hc
  rw [mem_closedBall,dist_eq_norm,not_le] at hz'
  have hu : 0 < ‖z-o‖ := by linarith
  let w : ℂ := (z-o)/↑‖z-o‖*r
  have hw : ‖w‖ = r := by
    unfold w
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,
      div_self hu.ne',one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hw' : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hr : 0 < ‖w‖)
  have h1 : Balanced (pulled q o w) r := hw ▸ pulled_balanced hm hn hw'
  have h2 : Balanced (pulled q o (-w)) r := by
    have := pulled_balanced hm hn (neg_ne_zero.mpr hw')
    rwa [norm_neg,hw] at this
  have hρ : 2 < ((z-o)/w).re := by
    have he : (z-o)/w = ↑(‖z-o‖/r : ℝ) := by
      have h := norm_pos_iff.mp hu
      have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have ht : (↑‖z-o‖ : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      unfold w
      push_cast
      field_simp
    rw [he,Complex.ofReal_re,lt_div_iff₀ hr]
    exact hz'
  obtain ⟨p,hp,hs⟩ := h1.star_exists ((pulled_body hw').mpr hz) hρ
  have hn' : 0 < W (profile (pulled q o (-w)) r) (-p) := by
    rw [pulled_reflect,neg_neg];exact hs.positive
  have hh (t : ℝ) : W (profile (pulled q o (-w)) r) t ≤ W (profile (pulled q o (-w)) r) (-p) := by
    rw [pulled_reflect,pulled_reflect,neg_neg];exact hs.maximum _
  exact Or.inr ⟨o,w,p,hw,by linarith [h2.exclude_right hh hn'],hp,h1,h2,hs,h2.star hn' hh⟩
#print axioms normalized_split
end Split509
