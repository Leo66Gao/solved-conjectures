import StarOptimal
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

structure VerticalGrowth (g : Field2) : Prop where
  cont : Continuous (Function.uncurry g)
  nonneg : ∀ x t, 0 ≤ g x t
  large : ∀ H : ℝ, ∃ B : ℝ, ∀ x t, g x t ≤ H → |t| ≤ B

lemma G_growth : VerticalGrowth G where
  cont := by
    exact slit_continuous.comp (show Continuous (fun p : ℝ × ℝ => xy p.1 p.2) by unfold xy;fun_prop)
  nonneg := G_nonneg
  large := by
    intro H
    refine ⟨exp H + 1, ?_⟩
    intro x t ht
    have hu := (Complex.abs_im_le_norm _).trans (radial_slit (xy x t))
    rw [xy_im] at hu
    exact hu.trans (add_le_add_left (exp_le_exp.mpr ht) _)

lemma profile_growth (hn : q.natDegree ≠ 0) (hr : 0 < r) : VerticalGrowth (profile q r) where
  cont := (green_continuous q hr).comp
    (show Continuous (fun p : ℝ × ℝ => xy p.1 p.2) by unfold xy;fun_prop)
  nonneg := prof_nn hn hr
  large := by
    intro H
    have hd := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)
    have hc := (q.isProperMap_eval hd).isCompact_preimage
      (isCompact_closedBall (0 : ℂ) (exp (H*q.natDegree+log (r^q.natDegree))))
    obtain ⟨B,hB⟩ := hc.isBounded.exists_norm_le
    refine ⟨B,?_⟩
    intro x t ht
    have hh : 0 < (q.natDegree : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [profile,green,inv_mul_eq_div,div_le_iff₀ hh,sub_le_iff_le_add] at ht
    have hz := (log_le_iff_le_exp
      ((pow_pos hr q.natDegree).trans_le (le_max_left _ _))).mp ht
    have h : ‖xy x t‖ ≤ B := hB _ (by
      rw [mem_preimage,mem_closedBall,dist_zero_right];exact (le_max_right _ _).trans hz)
    simpa using (Complex.abs_im_le_norm _).trans h

variable {g : Field2}

lemma payoff_cont (hg : VerticalGrowth g) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => payoff g p.1.1 p.1.2 p.2) := by
  let v := fun (p : (ℝ × ℝ) × ℝ) t => max (p.2 - g p.1.1 t) 0
  have hc : Continuous (fun p => ∫ t, v p t) := by
    rw [continuous_iff_continuousAt]
    intro p
    let H := |p.2| + 1
    have hp : p.2 < H := by unfold H;linarith [le_abs_self p.2]
    have hH : 0 < H := by unfold H;positivity
    obtain ⟨B,hB⟩ := hg.large H
    have hInt : IntegrableOn (fun _ => H) (Icc (-B) B) volume :=
      integrableOn_const (measure_Icc_lt_top.ne)
    apply continuousAt_of_dominated (bound_integrable := hInt.integrable_indicator measurableSet_Icc)
    · filter_upwards with p'
      have h : Continuous (v p') :=
        (continuous_const.sub (hg.cont.comp (continuous_const.prodMk continuous_id))).max continuous_const
      exact h.aestronglyMeasurable
    · filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hp)] with p' hp'
      filter_upwards with t
      change p'.2 < H at hp'
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _ : 0 ≤ v p' t)]
      by_cases h : t ∈ Icc (-B) B
      · rw [indicator_of_mem h];exact max_le (by linarith [hg.nonneg p'.1.1 t]) hH.le
      rw [indicator_of_notMem h]
      have ht : H < g p'.1.1 t := lt_of_not_ge (fun hh => h (abs_le.mp (hB _ _ hh)))
      exact max_le (by linarith) le_rfl
    · filter_upwards with t
      have h : Continuous (fun p : (ℝ × ℝ) × ℝ => v p t) :=
        (continuous_snd.sub (hg.cont.comp ((continuous_fst.comp continuous_fst).prodMk
          continuous_const))).max continuous_const
      exact h.continuousAt
  exact (show Continuous (fun p : (ℝ × ℝ) × ℝ => 2*p.1.2*p.2) by fun_prop).sub hc

lemma integral_G_payoff (x : ℝ) (hy : 0 ≤ y) :
    (∫ t in Icc (-y) y, G x t) = payoff G x y (G x y) := by
  let I := Icc (-y) y
  have hc : IntegrableOn (fun _ => G x y) I volume := integrableOn_const measure_Icc_lt_top.ne
  have hi : IntegrableOn (G x) I volume := (G_cont x).continuousOn.integrableOn_compact isCompact_Icc
  have h : (∫ t, max (G x y - G x t) 0) = ∫ t in I, G x y - G x t := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s:=I) ?_).symm.trans ?_
    · intro t ht
      have hh : y < |t| := lt_of_not_ge (fun he => ht (abs_le.mp he))
      exact max_eq_right (sub_nonpos.mpr (vertical_mono (by rw [abs_of_nonneg hy]; exact hh.le) x))
    · exact setIntegral_congr_fun measurableSet_Icc (fun t ht =>
        max_eq_left (sub_nonneg.mpr (vertical_mono (by rw [abs_of_nonneg hy];exact abs_le.mpr ht) x)))
  have he : volume.real I = 2*y := by
    unfold I
    rw [volume_real_Icc_of_le (by linarith)]
    ring
  rw [payoff,h,integral_sub hc hi,setIntegral_const,he,smul_eq_mul]
  unfold I
  ring

lemma star_envelope (hn : q.natDegree ≠ 0) (hr : 0 < r) (hy : 0 ≤ y)
    {H : ℝ} (h : ∀ t ∈ Icc (-y) y, sample q x t ≤ H) :
    Wstar (profile q r) x y =
      W (profile q r) x + payoff G x y (G x y) -
      sSup (payoff (profile q r) x y '' Icc 0 (baseProfile q r H)) := by
  obtain ⟨T,ht,he⟩ := sample_threshold hn hy h
  have h₀ : 0 ≤ baseProfile q r T :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (log_le_log (by positivity) (le_max_left _ _)))
  have h₁ := profile_mono q hr ht.2
  have hx : IsGreatest (payoff (profile q r) x y '' Icc 0 (baseProfile q r H))
      (payoff (profile q r) x y (baseProfile q r T)) := by
    refine ⟨⟨baseProfile q r T,⟨h₀,h₁⟩,rfl⟩,?_⟩
    rintro a ⟨u,_,rfl⟩
    rw [payoff_eq hn hr he]
    exact payoff_le hn hr (sample_compact hn x T).measurableSet (sample_compact hn x T).isBounded he x u
  rw [star_by_threshold hn hr he,starCost,hx.csSup_eq,payoff_eq hn hr he,integral_G_payoff _ hy]

lemma star_cont (hn : q.natDegree ≠ 0) (hr : 0 < r) (hw : Continuous (W (profile q r)))
    (a R : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => Wstar (profile q r) (a+z.1) z.2)
      (Icc (-R,0) (R,R)) := by
  let g := profile q r
  let f := fun z : ℝ × ℝ => (a+z.1,z.2)
  have hf : Continuous f := by unfold f;fun_prop
  obtain ⟨H,hH⟩ := (isCompact_Icc (a:=(-R,-R)) (b:=(R,R))).exists_bound_of_continuousOn
    (f:=fun z : ℝ × ℝ => q.eval (xy (a+z.1) z.2)) (q.continuous.comp (by unfold xy;fun_prop)).continuousOn
  have hg := payoff_cont (profile_growth hn hr)
  have hs : Continuous (fun z : ℝ × ℝ => sSup (payoff g z.1 z.2 '' Icc 0 (baseProfile q r H))) :=
    isCompact_Icc.continuous_sSup (f:=fun (z : ℝ × ℝ) u => payoff g z.1 z.2 u) hg
  have hG := (payoff_cont G_growth).comp (continuous_id.prodMk G_growth.cont)
  apply ContinuousOn.congr (((hw.comp (continuous_fst.comp hf)).add
    (hG.comp hf)).sub (hs.comp hf)).continuousOn
  intro z hz
  have hsub : Icc (-z.2) z.2 ⊆ Icc (-R) R :=
    Icc_subset_Icc (neg_le_neg hz.2.2) hz.2.2
  exact star_envelope hn hr hz.1.2 (H:=H) (fun t ht =>
    hH (z.1,t) ⟨⟨hz.1.1,(hsub ht).1⟩,hz.2.1,(hsub ht).2⟩)
#print axioms star_cont
end Split509
