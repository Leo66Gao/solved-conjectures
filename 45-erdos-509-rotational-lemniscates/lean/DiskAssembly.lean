import RefEnergy
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped Gradient NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}
variable {E E₁ E₂ : Set ℂ} {f : ℂ → ℝ} {z : ℂ}



def energyGap (q : ℂ[X]) (r p : ℝ) (z : ℂ) :=
  ‖∇ (trialC q r p) z‖ ^ 2 - ‖∇ (refC p) z‖ ^ 2

def EnergyComparison : Prop :=
  ∀ {q : ℂ[X]} {r p : ℝ}, Balanced q r → -2 < p → p < 2 → StarInput (profile q r) p →
    Integrable (energyGap q r p) ∧ (∫ z, energyGap q r p z) ≤ 0

lemma Balanced.gap_eq (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) (T : ℝ) :
    (∫ z in closedBall 0 T, energyGap q r p z) =
    pairing (trial (profile q r) p) (trial (profile q r) p) T - pairing (U p) (U p) T := by
  have hl := hb.trial_local hp hp' hs
  have hu : planeOf (trialC q r p) = trial (profile q r) p := by
    ext x y;simp [planeOf,trialC,trial,profile]
  rw [←hu, local_energy_eq hl,ref_energy_eq hp]
  exact integral_sub (local_grad_sq_integrable hl T) (ref_int hp hp' T)

lemma Balanced.trial_comparison (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p)
    (hi : Integrable (energyGap q r p)) (he : (∫ z, energyGap q r p z) ≤ 0)
    (hd : 0 < d) :
    ∀ᶠ T in atTop, pairing (trial (profile q r) p) (trial (profile q r) p) T ≤ 2*π*(log T - log (ratio p) + d) := by
  have hm (T : ℝ) : MeasurableSet (closedBall (0:ℂ) T) := measurableSet_closedBall
  have hmono : Monotone (fun T => closedBall (0:ℂ) T) := fun _ _ hab => closedBall_subset_closedBall hab
  have hu : ⋃ T, closedBall (0:ℂ) T = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.mpr ?_
    exact ⟨‖z‖,by rw [Metric.mem_closedBall,dist_zero_right]⟩
  have ht := tendsto_setIntegral_of_monotone hm hmono (hi.integrableOn (s := ⋃ T, closedBall (0:ℂ) T))
  rw [hu,setIntegral_univ] at ht
  have hh := (ht.add (slit_limit hp hp')).eventually_lt_const
    ((show (∫ z, energyGap q r p z) + 0 ≤ 0 by simpa using he).trans_lt
      (show 0 < 2 * π * d by positivity))
  filter_upwards [hh] with T ht'
  rw [hb.gap_eq hp hp' hs,referenceEnergy] at ht'
  linarith

variable {o w : ℂ}
theorem direct_side_bound (H : EnergyComparison) (hm : q.Monic) (hn : q.natDegree ≠ 0)
    (hr : 0 < r) (hw : ‖w‖ = r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile (pulled q o w) r) p)
    (hb : Balanced (pulled q o w) r) :
    cap (side q r o w p) ≤ r * ratio p := by
  have hw' : 0 < ‖w‖ := hw.symm ▸ hr
  have hw0 := norm_pos_iff.mp hw'
  have ha : 0 < ratio p := by unfold ratio;linarith
  refine le_trans (cap_upper_local (side_compact hn r o w p) o w hw' ha ?_) (by rw [hw])
  intro d hd
  let v := trialC (pulled q o w) r p
  let P := fun z : ℂ => log ‖z‖ - log (ratio p) - d ≤ v z
  have hbd : IsBounded {z | P z}ᶜ := by
    rw [isBounded_def, compl_compl]
    exact trial_lower_at_infinity hm hn hr o hw hp hp' hd
  obtain ⟨B,hB⟩ := hbd.exists_norm_le
  have hl := hb.trial_local hp hp' hs
  have hu : planeOf v = trial (profile (pulled q o w) r) p := by
    ext x y;simp [v,planeOf,trialC,trial,profile]
  refine ⟨v,B+1,hl,?_,?_,?_⟩
  · intro z hz
    have hx : ((z-o)/w).re ≤ p := hz.2
    have hz' := (pulled_body (q:=q) (r:=r) (z:=z) (o:=o) hw0).mpr hz.1
    unfold v trialC
    rw [green_zero hz',transplant_zero hp hx]
    exact hd.le
  · intro z hz
    by_contra ht'
    exact (hB z ht').not_gt (by linarith)

  · rw [hu]
    obtain ⟨hi,he⟩ := H hb hp hp' hs
    exact (hb.trial_comparison hp hp' hs hi he hd).frequently

theorem split_of_energy (H : EnergyComparison) : BodySplit := by
  intro q r hm hn hr
  rcases normalized_split hm hn hr with hd | ⟨o,w,p,hw,hp,hp',h₁,h₂,hl,hh⟩
  · exact Or.inl hd
  right
  have hw' : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hr : 0 < ‖w‖)
  have hL := direct_side_bound H hm hn hr hw hp hp' hl h₁
  have hR := direct_side_bound H hm hn hr ((norm_neg w).trans hw)
    (by linarith : -2 < -p) (by linarith) hh h₂
  unfold ratio at hL hR
  have hu := union_sides q r o w p
  have hc := cap_body hm hn hr
  have na : (side q r o w p).Nonempty := by
    by_contra! h
    rw [h,empty_union] at hu
    rw [← hu,hc] at hR
    nlinarith
  have nb : (side q r o (-w) (-p)).Nonempty := by
    by_contra! h
    rw [h,union_empty] at hu
    rw [← hu,hc] at hL
    nlinarith
  have ca := side_compact hn r o w p
  have cb := side_compact hn r o (-w) (-p)
  have sep : Disjoint (closedConvexHull ℝ (side q r o w p))
      (closedConvexHull ℝ (side q r o (-w) (-p))) := by
    have hgap := fun z hz => strict_cut (z := z) hn hr hw' hl hz
    refine disjoint_left.mpr fun z ha hb => ?_
    have h₁ := hull_strict ca na (o := o) (w := w) (p := p)
      (fun u h => lt_of_le_of_ne h.2 (hgap u h.1)) z ha
    have h₂ := hull_strict cb nb (o := o) (w := -w) (p := -p)
      (fun u h => lt_of_le_of_ne h.2 (by rw [coord_neg,ne_eq,neg_inj]; exact hgap u h.1)) z hb
    rw [coord_neg] at h₂
    linarith
  refine ⟨⟨_,_⟩,⟨na,nb,ca,cb,sep.mono subset_closedConvexHull
    subset_closedConvexHull,hu⟩,sep,?_⟩
  change cap (side q r o w p) + cap (side q r o (-w) (-p)) ≤ r
  linarith

theorem finite_cover_of_energy (H : EnergyComparison) (q : ℂ[X])
    (hm : q.Monic) (hn : q.natDegree ≠ 0) : Cover (level q) 2 q.natDegree :=
  finite_cover_of_split q hm hn (transfer (split_of_energy H) hm hn)

theorem erdos_509_of_energy (H : EnergyComparison) :
    ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 →
      ∃ ι : Type, Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι) :=
  erdos_509_of_body_split (split_of_energy H)

#print axioms split_of_energy
#check finite_cover_of_energy
#check erdos_509_of_energy
#print axioms erdos_509_of_energy
end Split509
