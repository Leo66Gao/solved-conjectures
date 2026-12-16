import FluxLimit
import WeakExhaust
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509.Weak


variable {q : ℂ[X]} {r p : ℝ}

/-- No relation among the chosen cutoff shapes is required from one
radius to the next. The plateau and the fixed Lipschitz bound suffice. -/
theorem energy_of_exhaust (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) {K C D : ℝ} (hK : 1 ≤ K) (hC : 0 < C)
    (h : ∀ᶠ S : ℝ in atTop, ∃ χ : Test, Exhaust p K C S χ ∧
      (∫ z, atGraph (green q r) χ z * ‖∇ (trialC q r p) z‖ ^2) -
      (∫ z, atGraph slitGreen χ z * ‖∇ (refC p) z‖ ^2) ≤ D/S) :
    (∫ z, ‖∇ (trialC q r p) z‖ ^2 - ‖∇ (refC p) z‖ ^2) ≤ 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let S := fun n : ℕ => (n:ℝ) + N
  have ht : Tendsto S atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlarge (n : ℕ) : N ≤ S n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  choose χ hχ herr using fun n => hN _ (hlarge n)
  have he (u : Pt) (hu : u ≠ (p,0)) : Tendsto (fun n => χ n u) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    have ht' : Tendsto (fun n => 2 / S n) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop ht
    filter_upwards [ht'.eventually (ge_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr hu))),
      ht.eventually (eventually_ge_atTop |u.1|),ht.eventually (eventually_ge_atTop |u.2|)]
      with n h₁ h₂ h₃
    exact ((hχ n).core u h₁ (h₂.trans ((by linarith [add_one_le_exp (S n)] : S n ≤ exp (S n)).trans
      (le_mul_of_one_le_left (exp_pos _).le hK))) h₃).symm
  have hlim := physical_limit hb hp hp' hs (χ:=χ) (fun n => (hχ n).smooth)
    (fun n => (hχ n).compact) (fun n u => by rw [abs_of_nonneg ((hχ n).nonneg u)]; exact (hχ n).le_one u)
    ⟨C,hC,fun n => (hχ n).lip⟩ he
  have hsmall : Tendsto (fun n => D / S n) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop ht
  exact le_of_tendsto_of_tendsto hlim hsmall (Eventually.of_forall herr)

#print axioms energy_of_exhaust
end Split509.Weak
