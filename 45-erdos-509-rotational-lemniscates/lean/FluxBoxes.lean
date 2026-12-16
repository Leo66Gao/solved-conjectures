import WeakExhaust
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509.Weak

private def box (a b c d B : ℝ) : Test :=
  (Icc a b ×ˢ Icc c d).indicator (fun _ => B)

private lemma box_nonneg (a b c d : ℝ) {B : ℝ} (hB : 0 ≤ B) (u : Pt) :
    0 ≤ box a b c d B u := indicator_nonneg (fun _ _ => hB) _

private lemma box_int (a b c d B : ℝ) : Integrable (box a b c d B) := by
  exact (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
    (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_ne_top)

private lemma box_eval {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (B : ℝ) :
    (∫ u, box a b c d B u) = (b-a)*(d-c)*B := by
  rw [box,integral_indicator (measurableSet_Icc.prod measurableSet_Icc), setIntegral_const,
    smul_eq_mul,Measure.volume_eq_prod,Measure.real,Measure.prod_prod, ENNReal.toReal_mul]
  change volume.real (Icc a b) * volume.real (Icc c d) * B = _
  rw [Real.volume_real_Icc_of_le hab,Real.volume_real_Icc_of_le hcd]

private lemma box_mid {K B S : ℝ} (hK : 1 ≤ K) (hB : 0 < B) (hS : 1 ≤ S) :
    ((2*(K * exp S) - -(2*(K * exp S)))*(S+1-0)) * (B/(K*exp S)^2) ≤ 16*B/S := by
  have hk := zero_lt_one.trans_le hK
  have hs := zero_lt_one.trans_le hS
  have hu : S^2/2 ≤ exp S := by simpa using Real.pow_div_factorial_le_exp S hs.le 2
  have h : (S+1)*S ≤ 4*(K*exp S) := by
    nlinarith [le_mul_of_one_le_left (exp_pos S).le hK]
  field_simp
  nlinarith

theorem error_majorant {p K B S : ℝ} (hK : 1 ≤ K) (hB : 0 < B) (hS : 1 ≤ S) :
    ∃ J : Test, Integrable J upperVolume ∧ (∫ u, J u ∂upperVolume) ≤ (100*B*(1+K))/S ∧
    ∀ u : Pt, 0 ≤ u.2 → 0 ≤ J u ∧
      (‖u-(p,0)‖ ≤ 2/S → B*S ≤ J u) ∧
      (|u.1| ≤ 2*(K * exp S) → u.2 ≤ S+1 → B/(K * exp S)^2 ≤ J u) ∧
      (|u.1| ≤ K * exp S → S ≤ u.2 → u.2 ≤ S+1 → B/(exp S * S) ≤ J u) := by
  let R := K * exp S
  let J₁ := box (p-2/S) (p+2/S) 0 (2/S) (B*S)
  let J₂ := box (-(2*R)) (2*R) 0 (S+1) (B/R^2)
  let J₃ := box (-R) R S (S+1) (B/(exp S * S))
  have hk := zero_lt_one.trans_le hK
  have hs := zero_lt_one.trans_le hS
  have hr : 0 < R := by unfold R; positivity
  have h₁ (u : Pt) : 0 ≤ J₁ u := box_nonneg _ _ _ _ (by positivity) _
  have h₂ (u : Pt) : 0 ≤ J₂ u := box_nonneg _ _ _ _ (by positivity) _
  have h₃ (u : Pt) : 0 ≤ J₃ u := box_nonneg _ _ _ _ (by positivity) _
  have hi₁ : Integrable J₁ := box_int _ _ _ _ _
  have hi₂ : Integrable J₂ := box_int _ _ _ _ _
  have hi₃ : Integrable J₃ := box_int _ _ _ _ _
  have hi := (hi₁.add hi₂).add hi₃
  have hle : upperVolume ≤ volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  refine ⟨J₁ + J₂ + J₃, hi.mono_measure hle,?_,?_⟩
  · have hnn : 0 ≤ᵐ[volume] J₁ + J₂ + J₃ :=
      Eventually.of_forall fun u => add_nonneg (add_nonneg (h₁ u) (h₂ u)) (h₃ u)
    apply (integral_mono_measure hle hnn hi).trans
    have e₁ : (∫ u, J₁ u) = 8*B/S := by
      unfold J₁
      rw [box_eval (by linarith [show 0 < 2/S by positivity]) (by positivity)]
      field_simp; ring
    have e₂ : (∫ u, J₂ u) ≤ 16*B/S := by
      unfold J₂
      rw [box_eval (by linarith) (by linarith)]
      exact box_mid hK hB hS
    have e₃ : (∫ u, J₃ u) = 2*K*B/S := by
      unfold J₃ R
      rw [box_eval (by linarith [show 0 < K * exp S by positivity]) (by linarith)]
      field_simp; ring
    rw [integral_add' (hi₁.add hi₂) hi₃,integral_add' hi₁ hi₂,e₁,e₃]
    refine (add_le_add_left (add_le_add_right e₂ _) _).trans ?_
    field_simp
    nlinarith [mul_pos hB hk]
  intro u hu
  simp only [Pi.add_apply]
  refine ⟨add_nonneg (add_nonneg (h₁ u) (h₂ u)) (h₃ u),?_,?_,?_⟩
  · intro hn
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,Real.norm_eq_abs,max_le_iff,
      abs_le] at hn
    have h : J₁ u = B*S := indicator_of_mem
      (show u ∈ Icc (p-2/S) (p+2/S) ×ˢ Icc 0 (2/S) from
        ⟨⟨by linarith [hn.1.1],by linarith [hn.1.2]⟩,hu,hn.2.2⟩) _
    linarith [h₂ u,h₃ u]
  · intro hx hv
    have h : J₂ u = B/R^2 := indicator_of_mem
      (show u ∈ Icc (-(2*R)) (2*R) ×ˢ Icc 0 (S+1) from ⟨abs_le.mp hx,hu,hv⟩) _
    change B / R^2 ≤ _
    linarith [h₁ u,h₃ u]
  · intro hx ht hv
    have h : J₃ u = B/(exp S * S) := indicator_of_mem
      (show u ∈ Icc (-R) R ×ˢ Icc S (S+1) from ⟨abs_le.mp hx,ht,hv⟩) _
    linarith [h₁ u,h₂ u]

#print axioms error_majorant
end Split509.Weak
