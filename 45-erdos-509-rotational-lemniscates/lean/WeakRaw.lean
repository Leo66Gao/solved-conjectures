import WeakKernel
import RegBound

open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

/-- The compact tensor need not have smooth coefficients at the crease. -/
structure Raw (A L M : Test) : Prop where
  ia : Integrable A
  il : Integrable L
  im : Integrable M
  ka : HasCompactSupport A
  kl : HasCompactSupport L
  km : HasCompactSupport M
  pa : Parity A 1
  pl : Parity L (-1)
  pm : Parity M 1

variable {χ f : Test} {p : ℝ}

def cutA (χ : Test) (p : ℝ) := evenExt (χ*Chart.A p)
def cutL (χ : Test) (p : ℝ) := oddExt (χ*Chart.L p)
def cutM (χ : Test) (p : ℝ) := evenExt (χ*Chart.M p)

lemma compact_even (hk : HasCompactSupport χ) (f : Test) :
    HasCompactSupport (evenExt (χ*f)) := by
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.exists_norm_le
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Pt) R) ?_
  intro u hu
  have hn : χ (u.1,|u.2|) ≠ 0 := by
    intro he; exact hu (by simp [evenExt,he])
  have ht := hR _ (subset_tsupport _ hn)
  simpa [mem_closedBall,Prod.norm_def] using ht

lemma compact_odd (hk : HasCompactSupport χ) (f : Test) :
    HasCompactSupport (oddExt (χ*f)) :=
  HasCompactSupport.mul_left (f := fun u : Pt =>
    (if u.2 = 0 then 0 else if u.2 < 0 then -1 else 1)) (compact_even hk f)

lemma meas_even (hf : Measurable f) : Measurable (evenExt f) :=
  hf.comp (show Measurable (fun u : Pt => (u.1,|u.2|)) from (continuous_fst.prodMk continuous_snd.abs).measurable)

lemma meas_odd (hf : Measurable f) : Measurable (oddExt f) := by
  have h : Measurable (fun u : Pt => (if u.2 = 0 then (0:ℝ) else if u.2 < 0 then -1 else 1)) :=
    Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const measurable_const)
  exact h.mul (meas_even hf)

lemma odd_le (f : Test) (u : Pt) : ‖oddExt f u‖ ≤ ‖evenExt f u‖ := by
  unfold evenExt oddExt
  split_ifs <;> simp

lemma compact_int (hf : Measurable f) (hk : HasCompactSupport f) {C : ℝ}
    (h : ∀u, ‖f u‖ ≤ C) : Integrable f := by
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport f)
  · have hi : IntegrableOn (fun _ : Pt => C) (tsupport f) :=
      integrableOn_const hk.isCompact.measure_lt_top.ne
    exact hi.mono' hf.aestronglyMeasurable (Eventually.of_forall h)
  exact fun _ => image_eq_zero_of_notMem_tsupport

lemma cutBound (hp : -2 < p) (hp' : p < 2) (hχ : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (hp0 : (p,0) ∉ tsupport χ) :
    ∃ C>0, ∀u, ‖cutA χ p u‖ ≤ C ∧ ‖cutL χ p u‖ ≤ C ∧ ‖cutM χ p u‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := Chart.coeff_bound hp hp' hk.isCompact hp0
  obtain ⟨D,hD,hd⟩ := compact_bound hk hχ.continuous
  refine ⟨(D+1)*C,by positivity,?_⟩
  intro u
  let v : Pt := (u.1,|u.2|)
  have ht (f : Test) (hf : v ∈ tsupport χ → |f v| ≤ C) :
      ‖evenExt (χ*f) u‖ ≤ (D+1)*C := by
    change ‖χ v * f v‖ ≤ _
    by_cases hz : v ∈ tsupport χ
    · rw [norm_mul,Real.norm_eq_abs (f v)]
      exact mul_le_mul ((hd v).trans (by linarith)) (hf hz) (abs_nonneg _) (by positivity)
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,norm_zero]
    positivity
  have h' (hz : v ∈ tsupport χ) := h v hz (abs_nonneg _)
  exact ⟨ht _ (fun hz => (h' hz).1), (odd_le _ _).trans (ht _ (fun hz => (h' hz).2.1)),
    ht _ (fun hz => (h' hz).2.2)⟩

theorem cutRaw (hp : -2 < p) (hp' : p < 2) (hχ : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (hp0 : (p,0) ∉ tsupport χ) :
    Raw (cutA χ p) (cutL χ p) (cutM χ p) := by
  obtain ⟨_,_,h⟩ := cutBound hp hp' hχ hk hp0
  have hm := hχ.continuous.measurable
  exact ⟨compact_int (meas_even (hm.mul (Chart.measurable_A p))) (compact_even hk _) (fun u => (h u).1),
    compact_int (meas_odd (hm.mul (Chart.measurable_L p))) (compact_odd hk _) (fun u => (h u).2.1),
    compact_int (meas_even (hm.mul (Chart.measurable_M p))) (compact_even hk _) (fun u => (h u).2.2),
    compact_even hk _,compact_odd hk _,compact_even hk _,parity_evenExt _,parity_oddExt _,parity_evenExt _⟩

end Weak
#print axioms Weak.cutRaw
end Split509
