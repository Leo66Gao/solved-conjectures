import RegBottom
import RegBound
import WeakCurl
/-!
Change of variables and compact support for the confocal flux. The transformed
strips are rectangles in (u,s), so their divergence theorem needs only the
ordinary one-dimensional fundamental theorem, including on the two rays.
-/
open Set Real Filter Topology MeasureTheory Metric
open scoped ContDiff
noncomputable section
namespace Split509.Chart
open Weak
variable {p x s u : ℝ} {f g φ : Test} {z : ℝ × ℝ}

def across (f φ : Test) : Test := fun z => -normal f φ (grid z)
def along (f φ : Test) : Test := fun z => width z.2 * fluxS f φ (grid z)

lemma normal_smooth (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    ContDiffAt ℝ 1 (normal f φ) z :=
  (((speed_smooth z).of_le le_top).mul (fluxS_smooth hf hφ)).sub (fluxX_smooth hf hφ)

lemma across_smooth (hf : ContDiffAt ℝ 3 f (grid z)) (hφ : ContDiffAt ℝ 2 φ (grid z)) :
    ContDiffAt ℝ 1 (across f φ) z :=
  ((normal_smooth hf hφ).fun_comp z (grid_smooth.contDiffAt.of_le le_top)).neg

lemma along_smooth (hf : ContDiffAt ℝ 3 f (grid z)) (hφ : ContDiffAt ℝ 2 φ (grid z)) :
    ContDiffAt ℝ 1 (along f φ) z :=
  (show ContDiffAt ℝ 1 (fun t : ℝ × ℝ => width t.2) z from contDiffAt_const.mul contDiffAt_snd.cosh).mul
    ((fluxS_smooth hf hφ).fun_comp z (grid_smooth.contDiffAt.of_le le_top))

lemma grid_horizontal (h : DifferentiableAt ℝ f (grid (u,s))) :
    HasDerivAt (fun t => f (grid (t,s))) (width s * dx f (grid (u,s))) u := by
  have hh : HasDerivAt (fun t => grid (t,s)) (width s,0) u := by
    simpa [grid] using (((hasDerivAt_id' u).mul_const (width s)).prodMk (hasDerivAt_const _ s))
  have hd := h.hasFDerivAt.comp_hasDerivAt u (f := fun t => grid (t,s)) hh
  rw [show ((width s,0) : ℝ × ℝ) = width s • ((1,0) : ℝ × ℝ)
    by ext <;> simp,map_smul] at hd
  exact hd

lemma across_dx (hf : ContDiffAt ℝ 3 f (grid (u,s))) (hφ : ContDiffAt ℝ 2 φ (grid (u,s))) :
    dx (across f φ) (u,s) =
      -(width s * dx (normal f φ) (grid (u,s))) :=
  (dx_horizontal ((across_smooth hf hφ).differentiableAt one_ne_zero)).unique
    (grid_horizontal ((normal_smooth hf hφ).differentiableAt one_ne_zero)).neg

lemma along_ds (hf : ContDiffAt ℝ 3 f (grid (u,s))) (hφ : ContDiffAt ℝ 2 φ (grid (u,s))) :
    ds (along f φ) (u,s) =
      2 * sinh s * fluxS f φ (grid (u,s)) + width s * moving (fluxS f φ) (grid (u,s)) :=
  (ds_vertical ((along_smooth hf hφ).differentiableAt one_ne_zero)).unique
    ((width_deriv _).fun_mul (grid_move ((fluxS_smooth hf hφ).differentiableAt one_ne_zero)))

lemma width_speed (u s : ℝ) : width s * dx speed (grid (u,s)) = 2*sinh s := by
  have h := grid_horizontal ((speed_smooth (grid (u,s))).differentiableAt (by simp))
  simp only [grid_speed] at h
  simpa only [one_mul] using h.unique ((hasDerivAt_id' u).mul_const (2*sinh s))

theorem grid_div (hf : ContDiffAt ℝ 3 f (grid (u,s))) (hφ : ContDiffAt ℝ 2 φ (grid (u,s))) :
    dx (across f φ) (u,s) + ds (along f φ) (u,s) =
      width s * (action f φ (grid (u,s)) - density f (grid (u,s))*φ (grid (u,s))) := by
  have h₁ := (speed_smooth (grid (u,s))).differentiableAt (by simp)
  have h₂ := (fluxS_smooth hf hφ).differentiableAt one_ne_zero
  have h₃ := (fluxX_smooth hf hφ).differentiableAt one_ne_zero
  rw [across_dx hf hφ,along_ds hf hφ,← flux_div hf hφ]
  unfold normal
  rw [dx_minus (h₁.fun_mul h₂) h₃,dx_mul h₁ h₂,moving,← width_speed u]
  ring

lemma ev_dx_zero (he : f =ᶠ[𝓝 z] 0) : dx f =ᶠ[𝓝 z] 0 := by
  filter_upwards [he.fderiv (𝕜 := ℝ)] with w hw
  change fderiv ℝ f w (1,0) = 0
  rw [hw];simp

lemma ev_ds_zero (he : f =ᶠ[𝓝 z] 0) : ds f =ᶠ[𝓝 z] 0 := by
  filter_upwards [he.fderiv (𝕜 := ℝ)] with w hw
  change fderiv ℝ f w (0,1) = 0
  rw [hw];simp

lemma action_zero (he : φ =ᶠ[𝓝 z] 0) (f : Test) : action f φ z = 0 := by
  simp only [action, (ev_ds_zero (ev_ds_zero he)).eq_of_nhds,
    (ev_dx_zero (ev_ds_zero he)).eq_of_nhds,(ev_dx_zero (ev_dx_zero he)).eq_of_nhds,
    Pi.zero_apply,mul_zero,sub_zero,add_zero]

lemma flux_zero (he : φ =ᶠ[𝓝 z] 0) (f : Test) :
    fluxX f φ =ᶠ[𝓝 z] 0 ∧ fluxS f φ =ᶠ[𝓝 z] 0 := by
  have hh : curlTerm f φ =ᶠ[𝓝 z] 0 := by
    filter_upwards [he] with v hv
    simp [curlTerm,hv]
  apply Filter.eventually_and.mp
  filter_upwards [he,ev_dx_zero he,ev_ds_zero he,ev_dx_zero hh,ev_ds_zero hh] with v h h₁ h₂ h₃ h₄
  simp [fluxX,fluxS,h,h₁,h₂,h₃,h₄,rawX,rawS]

lemma grid_zero (he : grid z ∉ tsupport φ) (f : Test) :
    across f φ =ᶠ[𝓝 z] 0 ∧ along f φ =ᶠ[𝓝 z] 0 := by
  obtain ⟨h₁,h₂⟩ := flux_zero (notMem_tsupport_iff_eventuallyEq.mp he) f
  apply Filter.eventually_and.mp
  filter_upwards [(grid_smooth.continuous.tendsto z).eventually h₁,
    (grid_smooth.continuous.tendsto z).eventually h₂] with w h₁ h₂
  simp [across,normal,along,h₁,h₂]

lemma grid_norm (z : ℝ × ℝ) : ‖z‖ ≤ ‖grid z‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  apply max_le_max _ le_rfl
  change ‖z.1‖ ≤ ‖z.1 * width z.2‖
  rw [norm_mul, Real.norm_eq_abs (width _),abs_of_pos (width_pos _)]
  exact le_mul_of_one_le_right (norm_nonneg _) (by unfold width;linarith [one_le_cosh z.2])

lemma grid_compact (hk : HasCompactSupport φ) : IsCompact (grid ⁻¹' tsupport φ) := by
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.exists_norm_le
  refine (isCompact_closedBall (0 : ℝ × ℝ) R).of_isClosed_subset
    ((isClosed_tsupport φ).preimage grid_smooth.continuous) ?_
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  exact (grid_norm z).trans (hR _ hz)

lemma across_compact (hk : HasCompactSupport φ) (f : Test) : HasCompactSupport (across f φ) :=
  HasCompactSupport.of_support_subset_isCompact (grid_compact hk)
    (fun z hz => by by_contra he; exact hz (grid_zero he f).1.eq_of_nhds)

lemma along_compact (hk : HasCompactSupport φ) (f : Test) : HasCompactSupport (along f φ) :=
  HasCompactSupport.of_support_subset_isCompact (grid_compact hk)
    (fun z hz => by by_contra he; exact hz (grid_zero he f).2.eq_of_nhds)

def cell (p : ℝ) (T : Test → Test) : Test :=
  fun z => if |z.1| ≤ 1 then T (high p) z else T (low p) z

def xa (φ : Test) (f : Test) : Test := dx (across f φ)
def sa (φ : Test) (f : Test) : Test := ds (along f φ)
def scaled (φ : Test) (f : Test) : Test := fun z => width z.2 * action f φ (grid z)

lemma branch_cell (p : ℝ) (φ : Test) (u : ℝ) (hs : 0 ≤ s) :
    cell p (scaled φ) (u,s) =
      width s * action (branch p (grid (u,s))) φ (grid (u,s)) := by
  dsimp only [cell,scaled,branch,grid]
  by_cases hu : |u| ≤ 1
  · rw [if_pos hu,if_pos (grid_upper hu hs)]
  · rw [if_neg hu,if_neg (not_le.mpr (grid_lower (not_le.mp hu) s))]

lemma upperVolume_eq : upperVolume = volume.restrict {z : ℝ × ℝ | 0 ≤ z.2} := by
  have he : {z : ℝ × ℝ | 0 ≤ z.2} = univ ×ˢ Ici 0 := by ext; simp
  rw [he,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]

lemma smooth_high_grid (hp : -2 < p) (hp' : p < 2) (hp0 : (p,0) ∉ tsupport φ)
    (h : grid z ∈ tsupport φ) (hz : 0 ≤ z.2) (hu : |z.1| ≤ 1) :
    ContDiffAt ℝ 3 (high p) (grid z) := by
  have hn : z.1*width z.2 ≠ p ∨ z.2 ≠ 0 := by
    by_contra! h'
    have h₀ : grid z = (p,0) := Prod.ext h'.1 h'.2
    exact hp0 (h₀ ▸ h)
  exact (high_smooth hp hp' (grid_upper hu hz) hn).of_le le_top

lemma smooth_low_grid (hp : -2 < p) (hp' : p < 2) (hu : 1 ≤ |z.1|) :
    ContDiffAt ℝ 3 (low p) (grid z) :=
  (low_smooth hp hp' (grid_outer hu) z.2).of_le
    (WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top))

lemma cell_integrable (hp : -2 < p) (hp' : p < 2) (hk : HasCompactSupport φ)
    (hp0 : (p,0) ∉ tsupport φ) {T : Test → Test}
    (ht : ∀ {f z}, ContDiffAt ℝ 3 f (grid z) → ContinuousAt (T f) z)
    (ht0 : ∀ f z, grid z ∉ tsupport φ → T f z = 0) :
    Integrable (cell p T) upperVolume := by
  let K := grid ⁻¹' tsupport φ
  have hh : IsCompact K := grid_compact hk
  let U := {z : ℝ × ℝ | 0 ≤ z.2}
  have hU : IsClosed U := isClosed_le continuous_const continuous_snd
  let I := {z : ℝ × ℝ | |z.1| ≤ 1}
  let J := {z : ℝ × ℝ | 1 ≤ |z.1|}
  have hI : IsClosed I := isClosed_le continuous_fst.abs continuous_const
  have hJ : IsClosed J := isClosed_le continuous_const continuous_fst.abs
  have hi : ContinuousOn (T (high p)) ((K ∩ U) ∩ I) := fun _ hz =>
    (ht (smooth_high_grid hp hp' hp0 hz.1.1 hz.1.2 hz.2)).continuousWithinAt
  have hj : ContinuousOn (T (low p)) ((K ∩ U) ∩ J) := fun _ hz =>
    (ht (smooth_low_grid hp hp' hz.2)).continuousWithinAt
  have hk' := hh.inter_right hU
  have ha : IntegrableOn (cell p T) ((K ∩ U) ∩ I) :=
    (hi.integrableOn_compact (hk'.inter_right hI)).congr_fun
      (fun _ hz => (if_pos hz.2).symm) (hk'.inter_right hI).measurableSet
  have hb : IntegrableOn (cell p T) ((K ∩ U) ∩ Iᶜ) := by
    have hs : (K ∩ U) ∩ Iᶜ ⊆ (K ∩ U) ∩ J :=
      fun z hz => ⟨hz.1,(not_le.mp (show ¬ |z.1| ≤ 1 from hz.2)).le⟩
    exact ((hj.integrableOn_compact (hk'.inter_right hJ)).mono_set hs).congr_fun
      (fun _ hz => (if_neg hz.2).symm) (hk'.measurableSet.inter hI.measurableSet.compl)
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := K) ?_ ?_
  · rw [IntegrableOn,upperVolume_eq,Measure.restrict_restrict hh.measurableSet]
    exact (ha.union hb).mono_set (by tauto_set)
  · intro z hz
    unfold cell; split_ifs <;> exact ht0 _ z hz


lemma xa_int (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hp0 : (p,0) ∉ tsupport φ) : Integrable (cell p (xa φ)) upperVolume :=
  cell_integrable hp hp' hk hp0 (fun {f z} h =>
    (dx_smooth (n:=0) ((across_smooth h hf.contDiffAt).of_le (by norm_num))).continuousAt)
    (fun f z hz => (ev_dx_zero (grid_zero hz f).1).eq_of_nhds)

lemma sa_int (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hp0 : (p,0) ∉ tsupport φ) : Integrable (cell p (sa φ)) upperVolume :=
  cell_integrable hp hp' hk hp0 (fun {f z} h =>
    (ds_smooth (n:=0) ((along_smooth h hf.contDiffAt).of_le (by norm_num))).continuousAt)
    (fun f z hz => (ev_ds_zero (grid_zero hz f).2).eq_of_nhds)

lemma action_cts (hf : ContDiffAt ℝ 3 f z) (hφ : ContDiffAt ℝ 2 φ z) :
    ContinuousAt (action f φ) z := by
  have ha := (dx_two hf).continuousAt
  have hb := (ds_two hf).continuousAt
  have hc := (ds_smooth (n:=0) ((ds_one hφ).of_le (by norm_num))).continuousAt
  have hd := (dx_smooth (n:=0) ((ds_one hφ).of_le (by norm_num))).continuousAt
  have he := (dx_smooth (n:=0) ((dx_one hφ).of_le (by norm_num))).continuousAt
  exact (((ha.pow 2).mul hc).sub (((continuousAt_const.mul ha).mul hb).mul hd)).add
    ((hb.pow 2).mul he)

lemma scaled_int (hp : -2 < p) (hp' : p < 2) (hf : ContDiff ℝ 2 φ)
    (hk : HasCompactSupport φ) (hp0 : (p,0) ∉ tsupport φ) :
    Integrable (cell p (scaled φ)) upperVolume := by
  refine cell_integrable hp hp' hk hp0 ?_ ?_
  · intro f z h
    exact (show ContinuousAt (fun t : ℝ × ℝ => width t.2) z from
      by unfold width; fun_prop).mul
      ((action_cts h hf.contDiffAt).comp grid_smooth.continuous.continuousAt)
  · intro f z hz
    rw [scaled,action_zero (notMem_tsupport_iff_eventuallyEq.mp hz) f,mul_zero]

#print axioms grid_div
#print axioms scaled_int
end Split509.Chart
