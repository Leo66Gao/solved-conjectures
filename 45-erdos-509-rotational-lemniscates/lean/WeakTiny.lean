import WeakWindow
import RegPole

open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

variable {q : ℂ[X]} {r p : ℝ} {k : Test} {S δ : ℝ}

/-- The apparent pole in the tensor is first order, whereas the weight vanishes
to second order. The estimates are uniform for every mollifier small enough. -/
theorem tiny_coeff (hp : -2 < p) (hp' : p < 2) :
    ∃ B > (0:ℝ), ∀ᶠ S : ℝ in atTop, ∀u : Pt, 0 < u.2 → 1/S ≤ ‖u-(p,0)‖ →
    ‖u-(p,0)‖ ≤ 2/S → |Chart.A p u| ≤ B*S ∧ |Chart.L p u| ≤ B*S ∧ |Chart.M p u| ≤ B*S := by
  obtain ⟨B,hB,h⟩ := Chart.coeff_pole hp hp'
  obtain ⟨d,hd,hh⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨B,hB,?_⟩
  have ht : Tendsto (fun S : ℝ => 2 / S) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds hd)] with S hS hs u hu hlo hhi
  have he := hh (y := u) (by rw [dist_eq_norm]; exact hhi.trans_lt hs) hu
  have hb : B / ‖u-(p,0)‖ ≤ B*S :=
    (div_le_div_of_nonneg_left hB.le (by positivity) hlo).trans (by simp [div_eq_mul_inv])
  exact ⟨he.1.trans hb,he.2.1.trans hb,he.2.2.trans hb⟩

theorem tiny_Phi (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) :
    ∃ C>0, ∀ᶠ S : ℝ in atTop, ∀ {k : Test} {δ : ℝ}, Kernel k δ → δ < 1/S →
    ∀u : Pt, 0 < u.2 → ‖u-(p,0)‖ ≤ 2/S →
    |Phi q r p k u| ≤ C/S^2 ∧ |dx (Phi q r p k) u| ≤ C/S ∧ |ds (Phi q r p k) u| ≤ C/S := by
  obtain ⟨C,hC,d,hd,h⟩ := hb.H_lip hs hp hp'
  obtain ⟨_,_,_,hD,h₀⟩ := hb.H_quad hs hp hp'
  have hz : weight q r p (p,0) = 0 := by
    simpa [weight] using h₀ p 0 (by simpa using hD.le) le_rfl hD.le
  refine ⟨9*C,by positivity,?_⟩
  have ht : Tendsto (fun S : ℝ => 3 / S) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds hd)] with S hS hh k δ hk hδ u hu hhi
  have hi (w : Pt) (hw : w ∈ closedBall u (1/S)) : w ∈ closedBall (p,(0:ℝ)) (3/S) := by
    rw [←dist_eq_norm] at hhi
    apply mem_closedBall.mpr
    exact (dist_triangle w u (p,0)).trans
      ((add_le_add (mem_closedBall.mp hw) hhi).trans (by exact le_of_eq (by ring)))
  have hl := h (3/S) (by positivity) (le_of_lt hh)
  have he := hk.weight_ders (p := p) hb hu.le hδ (show 0 ≤ C*(3/S) by positivity)
    (fun v hv w hw => hl v (hi v hv) w (hi w hw))
  have hL : C * (3/S) ≤ 9*C/S := by rw [←mul_div_assoc];exact div_le_div_of_nonneg_right (by linarith) hS.le
  refine ⟨hk.weight_val hu.le hδ ?_,he.1.trans hL,he.2.trans hL⟩
  intro v hv _
  have ht' : |weight q r p v - weight q r p (p,0)| ≤ C * (3/S) * dist v (p,0) :=
    hl v (hi v hv) (p,0) (mem_closedBall_self (by positivity))
  rw [hz,sub_zero] at ht'
  exact ht'.trans ((mul_le_mul_of_nonneg_left (mem_closedBall.mp (hi v hv))
    (by positivity : 0 ≤ C * (3/S))).trans (by exact le_of_eq (by ring)))

end Weak
#print axioms Weak.tiny_Phi
#print axioms Weak.tiny_coeff
end Split509
