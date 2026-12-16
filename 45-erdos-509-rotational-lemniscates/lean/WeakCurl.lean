import WeakTensor
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

variable {A L M B C : Test}

abbrev upperVolume : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ici 0))

def curl (A L M : Test) : Test := ds (ds A) - ds (dx L) + dx (dx M)

lemma compact_ds (h : HasCompactSupport B) : HasCompactSupport (ds B) := by
  refine HasCompactSupport.of_support_subset_isCompact h.isCompact ?_
  intro u hu
  by_contra hn
  apply hu;rw [ds,fderiv_of_notMem_tsupport ℝ hn];rfl

lemma ds_sum (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C) : ds (B + C) = ds B + ds C := by
  ext u
  rw [ds,fderiv_add (hB.differentiable (by simp) u) (hC.differentiable (by simp) u)]
  rfl

lemma ds_sub (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C) : ds (B - C) = ds B - ds C := by
  ext u
  rw [ds,fderiv_sub (hB.differentiable (by simp) u) (hC.differentiable (by simp) u)]
  rfl

lemma Horiz.add (hB : Horiz B) (hC : Horiz C) : Horiz (B + C) := by
  obtain ⟨X,hX⟩ := hB
  obtain ⟨Y,hY⟩ := hC
  refine ⟨max X Y,?_⟩
  intro u hu
  rw [Pi.add_apply, hX _ (max_lt_iff.mp hu).1,hY _ (max_lt_iff.mp hu).2,add_zero]

lemma Horiz.sub (hB : Horiz B) (hC : Horiz C) : Horiz (B - C) := by
  obtain ⟨X,hX⟩ := hB
  obtain ⟨Y,hY⟩ := hC
  refine ⟨max X Y,?_⟩
  intro u hu
  rw [Pi.sub_apply, hX _ (max_lt_iff.mp hu).1,hY _ (max_lt_iff.mp hu).2,sub_zero]

lemma TensorTest.horiz (ht : TensorTest A L M) : Horiz (scalar A L M) :=
  ((compact_horiz ht.ka).sub (compact_horiz (compact_dx ht.kl)).prim).add
    (compact_horiz (compact_dx (compact_dx ht.km))).prim.prim

lemma TensorTest.smooth (ht : TensorTest A L M) : ContDiff ℝ ∞ (scalar A L M) :=
  (ht.a.sub (prim_smooth (dx_inf ht.l))).add (prim_smooth (prim_smooth (dx_inf (dx_inf ht.m))))

lemma TensorTest.first (ht : TensorTest A L M) :
    ds (scalar A L M) = ds A - dx L + prim (dx (dx M)) := by
  rw [scalar,ds_sum (B := A - prim (dx L)) (ht.a.sub (prim_smooth (dx_inf ht.l)))
    (prim_smooth (prim_smooth (dx_inf (dx_inf ht.m)))),ds_sub ht.a (prim_smooth (dx_inf ht.l)),
    ds_prim (dx_inf ht.l),ds_prim (prim_smooth (dx_inf (dx_inf ht.m)))]

lemma TensorTest.second (ht : TensorTest A L M) : ds (ds (scalar A L M)) = curl A L M := by
  rw [ht.first,ds_sum (B:=ds A - dx L) ((ds_inf ht.a).sub (dx_inf ht.l)) (prim_smooth (dx_inf (dx_inf ht.m))),
    ds_sub (ds_inf ht.a) (dx_inf ht.l),ds_prim (dx_inf (dx_inf ht.m)),curl]

lemma TensorTest.curl_smooth (ht : TensorTest A L M) : ContDiff ℝ ∞ (curl A L M) :=
  ((ds_inf (ds_inf ht.a)).sub (ds_inf (dx_inf ht.l))).add (dx_inf (dx_inf ht.m))

lemma TensorTest.curl_compact (ht : TensorTest A L M) : HasCompactSupport (curl A L M) :=
  ((compact_ds (compact_ds ht.ka)).sub (compact_ds (compact_dx ht.kl))).add (compact_dx (compact_dx ht.km))

lemma compact_slice (hk : HasCompactSupport B) (f : ℝ → ℝ × ℝ) (hf : ∀ t, ‖t‖ ≤ ‖f t‖) :
    HasCompactSupport (fun t => B (f t)) := by
  obtain ⟨X,hX⟩ := hk.isCompact.isBounded.exists_norm_le
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ) X) ?_
  intro t ht
  rw [mem_closedBall,dist_zero_right]
  exact (hf t).trans (hX _ (subset_tsupport _ ht))

lemma slice_x (hk : HasCompactSupport B) (s : ℝ) : HasCompactSupport (fun t => B (t,s)) :=
  compact_slice hk _ (fun t => by simp [Prod.norm_def])

lemma slice_s (hk : HasCompactSupport B) (x : ℝ) : HasCompactSupport (fun t => B (x,t)) :=
  compact_slice hk _ (fun t => by simp [Prod.norm_def])

lemma compact_limits {f : ℝ → ℝ} (hk : HasCompactSupport f) :
    Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0) := by
  obtain ⟨X,hX⟩ := hk.isCompact.isBounded.exists_norm_le
  have he (t : ℝ) (ht : X < |t|) : f t = 0 := by
    by_contra h
    exact ht.not_ge (hX t (subset_tsupport _ h))
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (-X)] with t ht
    exact (he t ((lt_neg.mp ht).trans_le (neg_le_abs t))).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop X] with t ht
    exact (he t (ht.trans_le (le_abs_self t))).symm

lemma integral_dx (hB : ContDiff ℝ ∞ B) (hk : HasCompactSupport B) (s : ℝ) :
    (∫ x, dx B (x,s)) = 0 := by
  have hi : Integrable (fun x => dx B (x,s)) :=
    ((dx_inf hB).continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (slice_x (compact_dx hk) s)
  obtain ⟨hl,hr⟩ := compact_limits (slice_x hk s)
  simpa only [sub_zero] using integral_of_hasDerivAt_of_tendsto
    (fun x => dx_eq (hB.differentiable (by simp)) x s) hi hl hr

lemma integral_ds (hB : ContDiff ℝ ∞ B) (hk : HasCompactSupport B) (x : ℝ) :
    (∫ s in Ici 0, ds B (x,s)) = -B (x,0) := by
  have hi : Integrable (fun s => ds B (x,s)) :=
    ((ds_inf hB).continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (slice_s (compact_ds hk) x)
  rw [integral_Ici_eq_integral_Ioi]
  simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0)
    (fun s _ => ds_eq (hB.differentiable (by simp)) x s) hi.integrableOn (compact_limits (slice_s hk x)).2

lemma TensorTest.zero_edge (ht : TensorTest A L M)
    (ha : ∀ x, ds A (x,0) = 0) (hl : ∀ x, L (x,0) = 0) (x : ℝ) :
    (ds A - dx L) (x,0) = 0 := by
  have he : dx L (x,0) = 0 := (dx_eq (ht.l.differentiable (by simp)) x 0).unique
    (by simpa only [hl] using (hasDerivAt_const x (0:ℝ)))
  rw [Pi.sub_apply,ha,he,sub_zero]

lemma TensorTest.edge (ht : TensorTest A L M)
    (ha : ∀ x, ds A (x,0) = 0) (hl : ∀ x, L (x,0) = 0) (x : ℝ) :
    ds (scalar A L M) (x,0) = 0 := by
  rw [ht.first,Pi.add_apply,ht.zero_edge ha hl]
  simp [prim]

/-- Cancellation of the subtracted constant W(p). -/
theorem TensorTest.curl_zero (ht : TensorTest A L M)
    (ha : ∀ x, ds A (x,0) = 0) (hl : ∀ x, L (x,0) = 0) :
    (∫ z, curl A L M z ∂upperVolume) = 0 := by
  let U := ds A - dx L
  let V := dx M
  have hU : ContDiff ℝ ∞ U := (ds_inf ht.a).sub (dx_inf ht.l)
  have hV : ContDiff ℝ ∞ V := dx_inf ht.m
  have kU : HasCompactSupport U := (compact_ds ht.ka).sub (compact_dx ht.kl)
  have kV : HasCompactSupport V := compact_dx ht.km
  have iU : Integrable (ds U) upperVolume :=
    (ds_inf hU).continuous.integrable_of_hasCompactSupport (compact_ds kU)
  have iV : Integrable (dx V) upperVolume :=
    (dx_inf hV).continuous.integrable_of_hasCompactSupport (compact_dx kV)
  have he : curl A L M = ds U + dx V := by
    rw [curl,← ds_sub (ds_inf ht.a) (dx_inf ht.l)]
  rw [he,integral_add' iU iV,integral_prod _ iU,integral_prod _ iV,
    integral_integral_swap (f:=fun x s => dx V (x,s)) iV]
  simp only [integral_ds hU kU,integral_dx hV kV,show ∀ x, U (x,0) = 0 from ht.zero_edge ha hl,
    neg_zero,integral_zero,add_zero]

end Weak
#print axioms Weak.TensorTest.curl_zero
end Split509
