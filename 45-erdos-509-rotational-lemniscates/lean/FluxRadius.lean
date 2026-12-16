import FluxLip
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}


variable {a c x t s v S C D : ℝ}

def e2 (s : ℝ) : ℝ := exp (2*s)

lemma e2_mono : Monotone e2 :=
  fun _ _ h => exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by norm_num))

lemma e2_log (hc : 0 < c) : e2 (log c) = c^2 := by
  rw [e2, two_mul, exp_add, exp_log hc,sq]

lemma e2_radius (hc : 1 ≤ c) (hC : 0 < C) (h : |a - log c| * c^2 ≤ C) :
    |e2 a - c^2| ≤ 2*e2 C*C := by
  have hc' := zero_lt_one.trans_le hc
  have hr := e2_log hc'
  have hu := (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hc (n:=2))).trans h
  have hA : e2 a ≤ e2 C * c^2 := by
    have hh := e2_mono (show a ≤ C + log c by linarith [(abs_le.mp hu).2])
    unfold e2 at hh
    rw [mul_add,exp_add] at hh
    rw [←hr]; exact hh
  have haux (u v : ℝ) : e2 u - e2 v ≤ 2*(u-v)*e2 u := by
    have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*v-2*u)) (exp_pos (2*u)).le
    rw [exp_sub,div_mul_cancel₀ _ (exp_pos _).ne'] at h'
    unfold e2; linarith
  have h₁ := (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg c)).trans h
  have h₂ := (mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg c)).trans h
  have hC' : 1 ≤ e2 C := one_le_exp_iff.mpr (by positivity)
  rw [abs_le]
  constructor
  · have hh := haux (log c) a
    rw [hr] at hh
    linarith [le_mul_of_one_le_left hC.le hC']
  by_cases ha : a ≤ log c
  · have hh := e2_mono ha
    rw [hr] at hh
    exact (sub_nonpos.mpr hh).trans (by unfold e2; positivity)
  have hh := haux a (log c)
  rw [hr] at hh
  linarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr (not_le.mp ha).le),
    mul_le_mul_of_nonneg_left h₁ (by unfold e2; positivity : 0 ≤ e2 C)]

lemma near_radii (hb : Balanced q r) :
    ∃ D > (0:ℝ), ∃ T : ℝ, ∀ {s v : ℝ}, T ≤ s → s ≤ v → ∀ {x t : ℝ},
    clippedDiff (profile q r) x s t ≠ clippedDiff (profile q r) x v t →
      e2 s - D ≤ x^2+t^2 ∧ x^2+t^2 ≤ e2 v + D := by
  obtain ⟨C,hC,h⟩ := hb.green_decay
  obtain ⟨R,hR⟩ := tail_norm (h.and (tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 3)))
  obtain ⟨T,hT⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
    ((green_continuous q hb.radius).max slit_continuous).continuousOn
  let D := 2*e2 C*C + 2*e2 4*4
  have hD : 0 < D := by unfold D e2; positivity
  refine ⟨D,hD,T,?_⟩
  intro s v hT' hsv x t hd
  let z := xy x t
  change max (green q r z) s - max (slitGreen z) s ≠ max (green q r z) v - max (slitGreen z) v at hd
  have htop : s < max (green q r z) (slitGreen z) := by
    by_contra! hsmall
    rw [max_le_iff] at hsmall
    rw [max_eq_right hsmall.1,max_eq_right hsmall.2,max_eq_right (hsmall.1.trans hsv),
      max_eq_right (hsmall.2.trans hsv)] at hd
    exact hd (by ring)
  have hbot : min (green q r z) (slitGreen z) ≤ v := by
    by_contra! hlarge
    rw [lt_min_iff] at hlarge
    rw [max_eq_left (hsv.trans hlarge.1.le),max_eq_left (hsv.trans hlarge.2.le),
      max_eq_left hlarge.1.le,max_eq_left hlarge.2.le] at hd
    exact hd rfl
  have hzr : R < ‖z‖ := by
    by_contra! hzr
    have hv := hT z (by rwa [mem_closedBall,dist_zero_right])
    rw [Real.norm_eq_abs] at hv
    exact htop.not_ge ((le_abs_self _).trans (hv.trans hT'))
  obtain ⟨hg,hz⟩ := hR z hzr
  have h₁ := abs_le.mp (e2_radius (by linarith : 1 ≤ ‖z‖) hC hg)
  have h₂ := abs_le.mp (e2_radius (by linarith : 1 ≤ ‖z‖) (by norm_num : (0:ℝ)<4) (slit_decay z hz))
  have hs : ‖z‖ ^2 = x^2 + t^2 := by simpa [z] using xy_dist x t 0
  rw [← hs]
  have h₃ : 0 ≤ 2*e2 C*C := by unfold e2; positivity
  have h₄ : 0 ≤ 2*e2 4*4 := by unfold e2; positivity
  unfold D
  constructor
  · rcases lt_max_iff.mp htop with ha|ha <;> linarith [e2_mono ha.le]
  rcases min_le_iff.mp hbot with ha|ha <;> linarith [e2_mono ha]


lemma mismatch_cover {f : ℝ → ℝ} (hD : 0 < D)
    (h : ∀ t w, f t ≠ 0 → f w ≠ 0 → t^2 - w^2 ≤ D) :
    ∃ E : Set ℝ, IsCompact E ∧ volume.real E ≤ 4 * (D+1) ∧ ∀ t ∉ E, f t = 0 := by
  by_cases hn : ∀ t, f t = 0
  · exact ⟨∅,isCompact_empty, by simp; positivity,fun t _ => hn t⟩
  push Not at hn
  obtain ⟨w,hw⟩ := hn
  let I := fun c => Icc (c-(D+1)) (c+(D+1))
  have hi (c : ℝ) : volume.real (I c) = 2*(D+1) := by
    unfold I
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  refine ⟨I |w| ∪ I (-|w|),isCompact_Icc.union isCompact_Icc,
    (measureReal_union_le _ _).trans (by rw [hi,hi];linarith),?_⟩
  intro t ht
  by_contra ht'
  have hu (a b : ℝ) (ha : f a ≠ 0) (hb : f b ≠ 0) : |a| ≤ |b| + (D+1) := by
    by_contra! h'
    have h'' : 1 ≤ |a| + |b| := by linarith [abs_nonneg b]
    have hi := le_mul_of_one_le_right (show 0 ≤ |a|-|b| by linarith) h''
    nlinarith [h a b ha hb,sq_abs a,sq_abs b]
  have h₁ := hu t w ht' hw
  have h₂ := hu w t hw ht'
  apply ht
  rcases le_total 0 t with hh|hh
  · rw [abs_of_nonneg hh] at h₁ h₂
    exact .inl ⟨by linarith, by linarith⟩
  rw [abs_of_nonpos hh] at h₁ h₂
  exact .inr ⟨by linarith, by linarith⟩

lemma e2_chain {f : ℝ → ℝ} (h : ∀ s v, S ≤ s → s ≤ v → e2 v - e2 s ≤ 1 →
    |f s-f v| ≤ C * (v-s)) (hs : S ≤ s) (hv : s ≤ v) : |f s-f v| ≤ C * (v-s) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (e2 v - e2 s)
  induction n generalizing s with
  | zero =>
    exact h s v hs hv (by norm_num at hn; linarith)
  | succ n ih =>
    by_cases hsmall : e2 v - e2 s ≤ 1
    · exact h s v hs hv hsmall
    have hc : Continuous e2 := by unfold e2; fun_prop
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc hv hc.continuousOn
      (show e2 s + 1 ∈ Icc (e2 s) (e2 v) from ⟨by linarith,by linarith⟩)
    have h1 := h s u hs hu.1 (by linarith)
    have h2 := ih (hs.trans hu.1) hu.2 (by push_cast at hn; linarith)
    exact (abs_sub_le (f s) (f u) (f v)).trans (by linarith)


lemma vertical_strong (hb : Balanced q r) (p : ℝ) :
    ∃ C > (0:ℝ), ∃ T : ℝ, ∀ {s v : ℝ}, T ≤ s → T ≤ v → ∀ x : ℝ,
      |H (profile q r) p x s - H (profile q r) p x v| ≤ C * |s-v| := by
  obtain ⟨D,hD,T,h⟩ := near_radii hb
  let B := 2*D+1
  have hB : 0 < B := by unfold B; positivity
  let C := 8*(B+1)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,T,?_⟩
  intro s v hs hv x
  have hsmall (u w : ℝ) (hu : T ≤ u) (hw : u ≤ w) (he : e2 w - e2 u ≤ 1) :
      |H (profile q r) p x u - H (profile q r) p x w| ≤ C * (w-u) := by
    let f := fun t => clippedDiff (profile q r) x u t - clippedDiff (profile q r) x w t
    obtain ⟨E,hE,hvol,hoff⟩ := mismatch_cover (f:=f) hB (by
      intro a b ha hb'
      have h₁ := h hu hw (x:=x) (t:=a) (sub_ne_zero.mp ha)
      have h₂ := h hu hw (x:=x) (t:=b) (sub_ne_zero.mp hb')
      unfold B
      linarith)
    rw [←add_sub_add_right_eq_sub _ _ (W (profile q r) p),←hb.clipped_exact,←hb.clipped_exact,
      ←integral_sub (hb.clipped_int x u) (hb.clipped_int x w), ← Real.norm_eq_abs,
      ←setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
    refine (norm_setIntegral_le_of_norm_le_const (C:=2*|u-w|) hE.measure_lt_top ?_).trans ?_
    · intro t _
      dsimp only [f,clippedDiff]
      rw [Real.norm_eq_abs,sub_sub_sub_comm]
      apply (abs_sub _ _).trans
      rw [two_mul,max_comm _ u,max_comm _ w,max_comm (G x t) u,max_comm (G x t) w]
      exact add_le_add (abs_max_sub_max_le_abs _ _ _) (abs_max_sub_max_le_abs _ _ _)
    · apply (mul_le_mul_of_nonneg_left hvol (show 0 ≤ 2*|u-w| by positivity)).trans
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hw)]
      unfold C
      exact le_of_eq (by ring)
  rcases le_total s v with hu|hu
  · rw [abs_sub_comm s,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact e2_chain (f:=H (profile q r) p x) hsmall hs hu
  rw [abs_sub_comm (H _ _ _ _), abs_of_nonneg (sub_nonneg.mpr hu)]
  exact e2_chain (f:=H (profile q r) p x) hsmall hv hu

end Flux
open Flux
variable {q : ℂ[X]} {r : ℝ}

/-- On unit boxes at sufficiently large heights, the clipped potential has a
uniform Lipschitz bound in both variables. In the vertical direction, a change
of level affects only two short intervals, by the quadratic decay at infinity. -/
theorem Balanced.H_tail_lip2 (hb : Balanced q r) (p : ℝ) :
    ∃ C > (0:ℝ), ∃ S > (0:ℝ), ∀ (x s : ℝ), S ≤ s →
    ∀ u ∈ closedBall (x,s) 1, ∀ v ∈ closedBall (x,s) 1,
      |H (profile q r) p u.1 u.2 - H (profile q r) p v.1 v.2| ≤
        C * |u.1-v.1| + C * |u.2-v.2| := by
  obtain ⟨A,hA,T,h₁⟩ := horizontal_H hb p
  obtain ⟨B,hB,R,h₂⟩ := vertical_strong hb p
  refine ⟨max A B, hA.trans_le (le_max_left _ _), max 1 (max T R + 1),
    zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x s hs u hu v hv
  have hk (w : ℝ × ℝ) (h : w ∈ closedBall (x,s) 1) :
      |w.1-x| ≤ 1 ∧ max T R ≤ w.2 := by
    simp only [mem_closedBall,Prod.dist_eq,Real.dist_eq,max_le_iff] at h
    exact ⟨h.1,by linarith [(abs_le.mp h.2).1,(le_max_right 1 (max T R + 1)).trans hs]⟩
  obtain ⟨hu₁,hu₂⟩ := hk u hu
  obtain ⟨hv₁,hv₂⟩ := hk v hv
  apply (abs_sub_le _ (H (profile q r) p v.1 u.2) _).trans
  refine add_le_add ((h₁ ((le_max_left _ _).trans hu₂) hu₁ hv₁).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))) ?_
  have h := h₂ ((le_max_right _ _).trans hu₂) ((le_max_right _ _).trans hv₂) v.1
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

#print axioms Balanced.H_tail_lip2
end Split509
