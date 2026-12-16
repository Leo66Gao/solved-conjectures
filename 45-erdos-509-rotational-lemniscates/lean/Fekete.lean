import Enclosure

/-!
# A finite-charge alternative to the auxiliary Green function

These are logarithmic potentials clipped at a fixed positive radius.
All sums include the diagonal, with finite prescribed self-interaction.
-/

open Polynomial Set Real Metric Filter Topology MeasureTheory
noncomputable section
namespace Split509

def clipped (ε : ℝ) (u z : ℂ) : ℝ := log (max ε ‖z-u‖)

variable {S : Set ℂ} {s ε : ℝ} {n : ℕ}

theorem clipped_symm (ε : ℝ) (u z : ℂ) : clipped ε u z = clipped ε z u := by
  unfold clipped
  rw [norm_sub_rev]

theorem clipped_cont (he : 0 < ε) (u : ℂ) : Continuous (clipped ε u) := by
  exact (continuous_const.max (continuous_id.sub continuous_const).norm).log
    (fun z => (lt_of_lt_of_le he (le_max_left _ _)).ne')

theorem clipped_submean (he : 0 < ε) (u z : ℂ) :
    clipped ε u z ≤ circleAverage (clipped ε u) z ε := by
  have hg : green (X - C u) ε = clipped ε u - (fun _ => log ε) := by
    ext t
    simp [green,clipped]
  have hmm := green_submean he (X - C u) z he
  rw [hg, circleAverage_sub ((clipped_cont he u).continuousOn.circleIntegrable he.le)
    (circleIntegrable_const _ _ _),circleAverage_const,Pi.sub_apply] at hmm
  exact (sub_le_sub_iff_right _).mp hmm

lemma greedy_point (hne : S.Nonempty) (hs : 0 < s) (hcap : s < cap S)
    (he : 0 < ε) (w : Fin n → ℂ) :
    ∃ z ∈ S, (n : ℝ) * log s ≤ ∑ i, clipped ε (w i) z := by
  by_cases hn : n = 0
  · subst n
    obtain ⟨z,hz⟩ := hne
    exact ⟨z,hz,by simp⟩
  let q := ∏ i : Fin n, (X - C (w i))
  have hdeg : q.natDegree = n := by simp [q]
  have hq : q.Monic := monic_prod_X_sub_C w _
  have hx : ∃ z ∈ S, s^n < ‖q.eval z‖ := by
    by_contra! h
    apply hcap.not_ge
    change sInf (scales S) ≤ s
    exact csInf_le ⟨0,fun _ hu => hu.1⟩
      ⟨hs.le,q,hq,hdeg ▸ hn,fun z hz => by rw [body, mem_ofPred_eq,hdeg];exact h z hz⟩
  obtain ⟨z,hz,hgt⟩ := hx
  have hle : s^n ≤ ∏ i, max ε ‖z-w i‖ := by
    refine hgt.le.trans ?_
    simp only [q,eval_prod,eval_sub,eval_X,eval_C,norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => le_max_right _ _)
  have ht := log_le_log (pow_pos hs n) hle
  rw [log_pow,log_prod (fun i _ => (lt_of_lt_of_le he (le_max_left ε ‖z-w i‖)).ne')] at ht
  exact ⟨z,hz,ht⟩

theorem greedy_energy (hne : S.Nonempty) (hs : 0 < s) (hcap : s < cap S)
    (he : 0 < ε) (n : ℕ) :
    ∃ w : Fin n → ℂ, (∀ i, w i ∈ S) ∧
      (n : ℝ) * ((n : ℝ) - 1) * log s + (n : ℝ) * log ε ≤
        ∑ i, ∑ j, clipped ε (w i) (w j) := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp⟩
  | succ n ih =>
    obtain ⟨w,hw,hh⟩ := ih
    obtain ⟨z,hz,hgt⟩ := greedy_point hne hs hcap he w
    refine ⟨Fin.cons z w, Fin.cases hz hw, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.sum_univ_succ,Finset.sum_add_distrib,
      Nat.cast_succ]
    have hd : clipped ε z z = log ε := by simp [clipped,max_eq_left he.le]
    simp_rw [hd, clipped_symm ε z]
    linarith


/-- Interaction of circular charges, normalized by the square of the count. -/
def circleEnergy {n : ℕ} (ε : ℝ) (u : Fin n → ℂ) : ℝ :=
  (∑ i, ∑ j, circleAverage (clipped ε (u i)) (u j) ε) / (n:ℝ)^2

theorem clipped_scaling {w : ℂ} (o x y : ℂ) (hw : 0 < ‖w‖) (he : 0 < ε) :
    clipped (ε*‖w‖) x y =
      clipped ε ((x-o)/w) ((y-o)/w) + log ‖w‖ := by
  have ht : 0 < max ε (‖y-x‖/‖w‖) := he.trans_le (le_max_left _ _)
  unfold clipped
  rw [← sub_div, sub_sub_sub_cancel_right, norm_div, ← log_mul ht.ne' hw.ne',
    max_mul_of_nonneg _ _ hw.le,div_mul_cancel₀ _ hw.ne']

theorem normalized_greedy (hne : S.Nonempty) (hs : 0 < s) (hcap : s < cap S)
    (he : 0 < ε) (o w : ℂ) (hw : 0 < ‖w‖) (n : ℕ) (hn : 0 < n) :
    ∃ z : Fin n → ℂ, (∀ i, z i ∈ S) ∧
      log (s / ‖w‖) + (log ε - log (s / ‖w‖))/(n:ℝ) ≤
        circleEnergy ε (fun i => (z i - o) / w) := by
  obtain ⟨z,hz,h⟩ := greedy_energy hne hs hcap (mul_pos he hw) n
  let u := fun i => (z i-o)/w
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hub : (∑ i, ∑ j, clipped (ε * ‖w‖) (z i) (z j)) ≤
      ∑ i, ∑ j, (circleAverage (clipped ε (u i)) (u j) ε + log ‖w‖) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [clipped_scaling o _ _ hw he]
    exact add_le_add_left (clipped_submean he (u i) (u j)) _
  have htotal := h.trans hub
  simp only [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,log_mul he.ne' hw.ne'] at htotal
  refine ⟨z,hz,?_⟩
  rw [circleEnergy, le_div_iff₀ (sq_pos_of_pos hn'), log_div hs.ne' hw.ne']
  change _ ≤ ∑ i, ∑ j, circleAverage (clipped ε (u i)) (u j) ε
  rw [add_mul, sq, ← mul_assoc (_ / _), div_mul_cancel₀ _ hn'.ne']
  linarith

/-- Only sequences of equal circular test charges are needed: no smoothness,
    capacity attainment, or Green function of a cut piece is assumed. -/
theorem cap_from_circleEnergy {a : ℝ} (ha : 0 < a) (hne : S.Nonempty)
    (o w : ℂ) (hw : 0 < ‖w‖)
    (bound : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
      ∀ n : ℕ, 0 < n → ∀ z : Fin n → ℂ, (∀ i, z i ∈ S) →
        circleEnergy ε (fun i => (z i - o) / w) ≤ log a + δ) :
    cap S ≤ ‖w‖ * a := by
  by_contra! h
  obtain ⟨s,hsa,hsc⟩ := exists_between h
  have hs : 0 < s := (mul_pos hw ha).trans hsa
  have hlt : log a < log (s / ‖w‖) := log_lt_log ha
    ((lt_div_iff₀ hw).mpr (by linarith))
  obtain ⟨ε,he,hb⟩ := bound ((log (s/‖w‖) - log a) / 2) (by linarith)
  have ht : Tendsto (fun n : ℕ => log (s / ‖w‖) + (log ε - log (s/‖w‖))/(n : ℝ))
      atTop (𝓝 (log (s/‖w‖))) := by
    simpa using (tendsto_const_nhds (x := log (s/‖w‖))).add
      (tendsto_const_nhds (x := log ε - log (s/‖w‖)) |>.div_atTop tendsto_natCast_atTop_atTop)
  have hc : log (s/‖w‖) ≤ log a + (log (s/‖w‖) - log a) / 2 := by
    apply le_of_tendsto ht
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨z,hz,hb'⟩ := normalized_greedy hne hs hsc he o w hw n hn
    exact hb'.trans (hb n hn z hz)
  linarith

#print axioms clipped_submean
#print axioms normalized_greedy
#print axioms cap_from_circleEnergy
end Split509
