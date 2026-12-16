import Stretch

open Set Filter Topology MeasureTheory Real Polynomial
noncomputable section
namespace Split509

def masked (g : ℝ → ℝ → ℝ) (x : ℝ) (E I : Set ℝ) (v t : ℝ) :=
  g x t - G x t + I.indicator (fun _ => G x t) v - E.indicator (fun _ => g x t) v
def signedLine (g : ℝ → ℝ → ℝ) (x : ℝ) (E I : Set ℝ) (t : ℝ) :=
  masked g x E I t t
def moved (g : ℝ → ℝ → ℝ) (x : ℝ) (E I : Set ℝ) (e t : ℝ) :=
  masked g x E I t (t+e)

variable {q : ℂ[X]} {r x y e a : ℝ} {E I : Set ℝ} {g : ℝ → ℝ → ℝ}

lemma signed_integral (hc : Continuous (g x)) (h : Integrable (fun t => g x t - G x t))
    (hE : IsCompact E) (hI : IsCompact I) :
    Integrable (signedLine g x E I) ∧ (∫ t, signedLine g x E I t) =
      W g x + (∫ t in I, G x t) - ∫ t in E, g x t := by
  have he := (hc.continuousOn.integrableOn_compact hE (μ := volume)).integrable_indicator
    hE.measurableSet
  have hi := ((G_cont x).continuousOn.integrableOn_compact hI (μ := volume)).integrable_indicator
    hI.measurableSet
  have eq : signedLine g x E I = fun t =>
      g x t - G x t + I.indicator (G x) t - E.indicator (g x) t := by
    funext t
    simp [signedLine,masked,indicator]
  rw [eq]
  refine ⟨(h.add hi).sub he,?_⟩
  erw [integral_sub (h.add hi) he,integral_add h hi,
    integral_indicator hI.measurableSet,integral_indicator hE.measurableSet,W]

lemma moved_integral (hc : Continuous (g x)) (h : Integrable (fun t => g x t - G x t))
    (hE : IsCompact E) (hI : IsCompact I) (e : ℝ) :
    Integrable (moved g x E I e) ∧ (∫ t, moved g x E I e t) =
      ∫ t, signedLine g x ((fun u => u + -e) ⁻¹' E) ((fun u => u + -e) ⁻¹' I) t := by
  let f := signedLine g x ((fun u => u + -e) ⁻¹' E) ((fun u => u + -e) ⁻¹' I)
  have he : moved g x E I e = fun t => f (t+e) := by
    funext t
    have hr (S : Set ℝ) : t+e ∈ (fun u => u + -e) ⁻¹' S ↔ t ∈ S := by
      rw [mem_preimage]; simp
    have hid (S : Set ℝ) (u : ℝ) : S.indicator (fun _ => u) t =
        ((fun v => v + -e) ⁻¹' S).indicator (fun _ => u) (t+e) := by
      by_cases ht : t ∈ S
      · rw [indicator_of_mem ht,indicator_of_mem ((hr S).mpr ht)]
      · rw [indicator_of_notMem ht,indicator_of_notMem (mt (hr S).mp ht)]
    unfold f moved signedLine masked
    rw [hid I,hid E]
  rw [he]
  exact ⟨(signed_integral hc h (compact_shift hE _) (compact_shift hI _)).1.comp_add_right e,
    integral_add_right_eq_self f e⟩

lemma stretch_sum (hc : Continuous (g x)) (h : Integrable (fun t => g x t - G x t))
    (hE : IsCompact E) (hi : Icc (a-e) (a+e) ⊆ E) (he : 0 ≤ e) (hey : e ≤ y) :
    (∫ t, moved g x E (Icc (-y) y) e t + moved g x E (Icc (-y) y) (-e) t) =
      (∫ t, signedLine g x (stretch E a e) (Icc (-(y+e)) (y+e)) t) +
      (∫ t, signedLine g x (stretch E a (-e)) (Icc (-(y-e)) (y-e)) t) := by
  let I := Icc (-y) y
  have hI : IsCompact I := isCompact_Icc
  have h₁ := moved_integral hc h hE hI e
  have h₂ := moved_integral hc h hE hI (-e)
  have h₃ (u : ℝ) := (signed_integral hc h (compact_shift hE u) (compact_shift hI u)).1
  have h₄ (u : ℝ) := (signed_integral hc h (stretch_compact hE a u) (stretch_compact hI 0 u)).1
  have hy : |e| ≤ y := by rwa [abs_of_nonneg he]
  rw [integral_add h₁.1 h₂.1,h₁.2,h₂.2,neg_neg,← integral_add (h₃ (-e)) (h₃ e),
    ← stretch_Icc hy, sub_eq_add_neg y e, ← stretch_Icc (show |-e| ≤ y by rwa [abs_neg]),
    ← integral_add (h₄ e) (h₄ (-e))]
  apply integral_congr_ae
  filter_upwards with t
  have hb : Icc (0-e) (0+e) ⊆ I := Icc_subset_Icc (by linarith) (by linarith)
  have hu := stretch_indicator t (fun _ => g x t) hi he
  have hv := stretch_indicator t (fun _ => G x t) hb he
  unfold signedLine masked
  unfold I at *
  linarith only [hu,hv]

theorem angle_bound (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (h : Integrable (fun t => profile q r x t - G x t))
    (hE : IsCompact E) (hlen : volume.real E = 2*y) (hi : Icc (a-e) (a+e) ⊆ E)
    (he : 0 ≤ e) (hey : e ≤ y) :
    (∫ t, moved (profile q r) x E (Icc (-y) y) e t +
      moved (profile q r) x E (Icc (-y) y) (-e) t) ≤
      Wstar (profile q r) x (y+e) + Wstar (profile q r) x (y-e) := by
  have hc := prof_cont hr q x
  have hl := stretch_length hE he hi
  rw [stretch_sum hc h hE hi he hey,
    (signed_integral hc h (stretch_compact hE a e) isCompact_Icc).2,
    (signed_integral hc h (stretch_compact hE a (-e)) isCompact_Icc).2]
  exact add_le_add (star_trial hn hr (stretch_compact hE a e) (by linarith [hl.1]) x)
    (star_trial hn hr (stretch_compact hE a (-e)) (by linarith [hl.2]) x)

end Split509
