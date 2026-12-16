import Annular
open Real Set Metric Filter Topology MeasureTheory
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509
variable {v : ℂ → ℝ} {u z : ℂ} {ε R B : ℝ} {L : ℝ≥0}

variable {n : ℕ} {u' : Fin n → ℂ}
def energyBall (v : ℂ → ℝ) (r : ℝ) := ∫ z in closedBall (0:ℂ) r, ‖∇ v z‖ ^ 2

lemma bounded_grad (hv : LipschitzWith L v) (z : ℂ) : ‖∇ v z‖ ≤ L := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ hv

lemma meas_grad (v : ℂ → ℝ) : Measurable (∇ v) :=
  (InnerProductSpace.toDual ℝ ℂ).symm.continuous.measurable.comp (measurable_fderiv ℝ v)

lemma pairing_integrable {w : ℂ → ℝ} {M : ℝ≥0}
    (hv : LipschitzWith L v) (hw : LipschitzWith M w) (r : ℝ) :
    IntegrableOn (fun z => inner ℝ (∇ v z) (∇ w z)) (closedBall (0:ℂ) r) := by
  have hm := (continuous_inner (𝕜 := ℝ)).measurable.comp ((meas_grad v).prodMk (meas_grad w))
  refine IntegrableOn.of_bound measure_closedBall_lt_top hm.aestronglyMeasurable ((L:ℝ)*M) ?_
  filter_upwards with z
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (bounded_grad hv z) (bounded_grad hw z)
    (norm_nonneg _) L.coe_nonneg)

lemma grad_sq_integrable (hv : LipschitzWith L v) (r : ℝ) :
    IntegrableOn (fun z => ‖∇ v z‖^2) (closedBall (0:ℂ) r) := by
  simpa only [real_inner_self_eq_norm_sq] using (pairing_integrable hv hv r)

lemma pair_integrable (hv : LipschitzWith L v) (he : 0 < ε) (hr : ε ≤ R) (u : ℂ) (r : ℝ) :
    IntegrableOn (fun z => inner ℝ (∇ v z) (annField u ε R z)) (closedBall (0:ℂ) r) := by
  apply Integrable.congr (pairing_integrable hv (lip_qlog he u R) r)
  apply ae_restrict_of_ae
  filter_upwards [grad_qlog he hr u] with z hz
  rw [hz]

lemma field_integrable (he : 0 < ε) (hr : ε ≤ R) (u w : ℂ) (r : ℝ) :
    IntegrableOn (fun z => inner ℝ (annField u ε R z) (annField w ε R z)) (closedBall (0:ℂ) r) := by
  apply Integrable.congr (pair_integrable (lip_qlog he u R) he hr w r)
  apply ae_restrict_of_ae
  filter_upwards [grad_qlog he hr u] with z hz
  rw [hz]

lemma gram_point (x : ℂ) (y : Fin n → ℂ) :
    (2*(n:ℝ)) * (∑ i, inner ℝ x (y i)) ≤
     (n:ℝ)^2 * ‖x‖^2 + (∑ i, ∑ j, inner ℝ (y i) (y j)) := by
  have ht := sq_nonneg ‖(n:ℝ) • x - ∑ i, y i‖
  rw [norm_sub_sq_real, norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n),
    mul_pow,real_inner_smul_left,← real_inner_self_eq_norm_sq (∑ i, y i),sum_inner] at ht
  simp_rw [inner_sum] at ht
  linarith

lemma gram_integral (hv : LipschitzWith L v) (he : 0 < ε) (hr : ε ≤ R) (u : Fin n → ℂ) (r : ℝ) :
    (2*(n:ℝ)) * (∑ i, ∫ z in closedBall (0:ℂ) r, inner ℝ (∇ v z) (annField (u i) ε R z)) ≤
     (n:ℝ)^2 * energyBall v r +
       (∑ i, ∑ j, ∫ z in closedBall (0:ℂ) r, inner ℝ (annField (u i) ε R z) (annField (u j) ε R z)) := by
  let k := fun i z => annField (u i) ε R z
  let μ := volume.restrict (closedBall (0:ℂ) r)
  have hc : ∀ i ∈ Finset.univ, Integrable (fun z => inner ℝ (∇ v z) (k i z)) μ :=
    fun i _ => pair_integrable hv he hr (u i) r
  have hb (i : Fin n) : ∀ j ∈ Finset.univ, Integrable (fun z => inner ℝ (k i z) (k j z)) μ :=
    fun j _ => field_integrable he hr (u i) (u j) r
  have hbs : ∀ i ∈ Finset.univ, Integrable (fun z => ∑ j, inner ℝ (k i z) (k j z)) μ :=
    fun i _ => integrable_finsetSum _ (hb i)
  have ha : Integrable (fun z => ‖∇ v z‖^2) μ := grad_sq_integrable hv r
  have h := integral_mono ((integrable_finsetSum _ hc).const_mul (2*(n:ℝ)))
    ((ha.const_mul ((n:ℝ)^2)).add (integrable_finsetSum _ hbs))
    (fun z => gram_point (∇ v z) (fun i => k i z))
  simp only [Pi.add_apply] at h
  rw [integral_add (ha.const_mul _) (integrable_finsetSum _ hbs),integral_const_mul,
    integral_const_mul,integral_finsetSum _ hc,integral_finsetSum _ hbs] at h
  simp_rw [fun i => integral_finsetSum _ (hb i)] at h
  exact h

/-- The diagonal charge is finite. No asymptotic approximation enters this inequality. -/
theorem finite_comparison (hv : LipschitzWith L v) (he : 0 < ε) (hB : 0 ≤ B)
    (hr : ε + 2*B ≤ R) {A C : ℝ} (hn : 0 < n)
    (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ ≤ B)
    (hav : ∀ i, A ≤ circleAverage v (u i) R - circleAverage v (u i) ε)
    (hen : energyBall v (R+B) ≤ 2*π*C) :
    circleEnergy ε u ≤ log R + C - 2*A := by
  have hr' : ε ≤ R := by linarith
  have hx (i : Fin n) : 2*π*A ≤ ∫ z in closedBall (0:ℂ) (R+B),
      inner ℝ (∇ v z) (annField (u i) ε R z) := by
    rw [integral_pair_localize _ _ _ (hu i),radial_identity hv _ he hr']
    exact mul_le_mul_of_nonneg_left (hav i) (by positivity)
  have hy (i j : Fin n) := ann_pair_upper he hr (hu i) (hu j)
  have h := le_trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hx i))
      (show 0 ≤ 2*(n:ℝ) by positivity))
    ((gram_integral hv he hr' u (R+B)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hen (sq_nonneg _))
        (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hy i j)))))
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [circleEnergy, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2 * π by positivity)
  linarith only [h]
#print axioms finite_comparison
end Split509
