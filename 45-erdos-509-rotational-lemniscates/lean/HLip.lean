import WLip
import GapStripe
import Mathlib.Analysis.Convex.Deriv
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}



lemma G_sublevel_width : ∃ K>0, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x y, G x y ≤ δ → |y| ≤ K*δ := by
  obtain ⟨L,hL⟩ := contDiff_sinh.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  refine ⟨2*L+1,by positivity,?_⟩
  intro δ hδ h x y hu
  have hh := hL.norm_sub_le (show δ ∈ Icc (0:ℝ) 1 from ⟨hδ.le,h⟩)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  rw [sinh_zero,sub_zero,sub_zero,norm_eq_abs,norm_eq_abs,abs_of_pos hδ] at hh
  linarith [G_vertical x y,sinh_le_sinh.mpr hu,(le_abs_self _).trans hh]

lemma H_core {δ K : ℝ} (hg : ∀ t, s ≤ profile q r x t) (hs : s ≤ δ)
    (hw : ∀ t, G x t ≤ δ → |t| ≤ K*δ) :
    H (profile q r) p x s = W (profile q r) x - W (profile q r) p -
      ∫ t in Icc (-(K*δ)) (K*δ), max (s-G x t) 0 := by
  have he : (fun t => hinge (profile q r) G x t s) = fun t => -max (s-G x t) 0 := by
    funext t
    rw [hinge,max_eq_right (sub_nonpos.mpr (hg t)),zero_sub]
  have hv (t) (ht : t ∉ Icc (-(K*δ)) (K*δ)) : max (s-G x t) 0 = 0 := by
    have hh : δ < G x t := not_le.mp (fun h => ht (abs_le.mp (hw t h)))
    exact max_eq_right (sub_nonpos.mpr (hs.trans hh.le))
  rw [H,he,integral_neg,deficit,setIntegral_eq_integral_of_forall_compl_eq_zero hv]
  ring

lemma G_core_diff {δ L K : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hL : 0 ≤ L)
    (u v : ℝ × ℝ)
    (h : ∀ t, |t| ≤ K*δ → |G u.1 t - G v.1 t| ≤ L*|u.1-v.1|) :
    |(∫ t in Icc (-(K*δ)) (K*δ), max (u.2-G u.1 t) 0) -
      (∫ t in Icc (-(K*δ)) (K*δ), max (v.2-G v.1 t) 0)| ≤
        (1+L)*dist u v*(2*K*δ) := by
  have hi (w : ℝ × ℝ) : Continuous (fun t => max (w.2-G w.1 t) 0) :=
    (continuous_const.sub (G_cont w.1)).max continuous_const
  have hd : |u.1-v.1| ≤ dist u v ∧ |u.2-v.2| ≤ dist u v := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact ⟨le_max_left _ _,le_max_right _ _⟩
  have hx : volume.real (Icc (-(K*δ)) (K*δ)) = 2*K*δ := by
    rw [Real.volume_real_Icc_of_le (by nlinarith)];ring
  rw [←integral_sub (hi u).integrableOn_Icc (hi v).integrableOn_Icc,←hx,←Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
  intro t ht
  simp only [Real.norm_eq_abs]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show (u.2-G u.1 t)-(v.2-G v.1 t) = (u.2-v.2)-(G u.1 t-G v.1 t) by ring]
  refine (abs_sub _ _).trans ?_
  linarith [h t (abs_le.mpr ht),mul_le_mul_of_nonneg_left hd.1 hL,hd.2]

theorem Balanced.H_lip (hb : Balanced q r) (hs : StarInput (profile q r) p)
    (hp : -2 < p) (hp' : p < 2) :
    ∃ C>0, ∃ d>0, ∀ δ : ℝ, 0 < δ → δ ≤ d →
      ∀ u ∈ closedBall (p,(0:ℝ)) δ, ∀ v ∈ closedBall (p,(0:ℝ)) δ,
      |H (profile q r) p u.1 u.2 - H (profile q r) p v.1 v.2| ≤ C * δ * dist u v := by
  obtain ⟨A,hA,B,hB,hW⟩ := hb.W_lip hs hp hp'
  obtain ⟨D,hD,hg⟩ := hb.gap_stripe hs
  obtain ⟨L,hL,E,hE,hG⟩ := G_central hp hp'
  obtain ⟨K,hK,hw⟩ := G_sublevel_width
  let d := min 1 (min B (min D (min E (E/K))))
  refine ⟨A+2*(1+L)*K,by positivity,d,by unfold d;positivity,?_⟩
  intro δ hδ hd u hu v hv
  obtain ⟨h1,h2,h3,h4,h5⟩ := show δ ≤ 1 ∧ δ ≤ B ∧ δ ≤ D ∧ δ ≤ E ∧ δ ≤ E/K by
    simpa only [d,le_min_iff] using hd
  have hh (t : ℝ × ℝ) (ht : t ∈ closedBall (p,(0:ℝ)) δ) :
      |t.1-p| ≤ δ ∧ |t.2| ≤ δ := by
    simpa only [mem_closedBall,Prod.dist_eq,Real.dist_eq,sub_zero,max_le_iff] using ht
  have hcore (t : ℝ × ℝ) (ht : t ∈ closedBall (p,(0:ℝ)) δ) :
      H (profile q r) p t.1 t.2 = W (profile q r) t.1 - W (profile q r) p -
        ∫ y in Icc (-(K*δ)) (K*δ), max (t.2-G t.1 y) 0 := by
    have hu := (le_abs_self t.2).trans (hh _ ht).2
    exact H_core (fun y => (hu.trans h3).trans (hg _ y ((hh _ ht).1.trans h3)).le) hu
      (hw δ hδ h1 _)
  have he := G_core_diff hδ hK hL u v (fun t ht =>
    hG _ _ _ ((hh _ hu).1.trans h4) ((hh _ hv).1.trans h4)
      (ht.trans (by linarith [(le_div_iff₀ hK).mp h5])))
  have hdx : |u.1-v.1| ≤ dist u v := by rw [Prod.dist_eq,Real.dist_eq];exact le_max_left _ _
  have hx := (hW δ hδ h2 _ _ (hh _ hu).1 (hh _ hv).1).trans
    (mul_le_mul_of_nonneg_left hdx (mul_pos hA hδ).le)
  rw [hcore _ hu,hcore _ hv,sub_sub_sub_comm,sub_sub_sub_cancel_right]
  refine (abs_sub _ _).trans ?_
  linarith
#print axioms Balanced.H_lip
end Split509
