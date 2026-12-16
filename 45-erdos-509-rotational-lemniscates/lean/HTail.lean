import Quadratic
import HLip
import Mathlib.Analysis.Convex.Deriv
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}



lemma Balanced.outer_affine (hb : Balanced q r) :
    ∃ B > 0, ∀ a u, a ≤ u → (∀ t ∈ Icc a u, B ≤ |t|) →
      2 * W (profile q r) ((a+u)/2) = W (profile q r) a + W (profile q r) u := by
  obtain ⟨A,hA⟩ := (body_compact hb.degree r).isBounded.exists_norm_le
  let B := max A 2 + 1
  have ha : A+1 ≤ B := add_le_add_left (le_max_left _ _) _
  have hb' : (2:ℝ)+1 ≤ B := add_le_add_left (le_max_right _ _) _
  refine ⟨B,by linarith,?_⟩
  intro a u hau hu
  let w := W (profile q r)
  have hc : Continuous w := hb.W_cont
  have H (x : ℝ) (hx : x ∈ Ioo a u) (δ : ℝ) (hδ : 0 < δ) :
      ∃ s ∈ Ioo 0 δ, π*w x = projectedAvg w x s := by
    obtain ⟨s,hs,hh⟩ := exists_between (lt_min hδ zero_lt_one)
    have hxl := hu x (Ioo_subset_Icc_self hx)
    have hh' (v : ℝ) (z : ℂ) (hz : z ∈ closedBall (xy x v) |s|) : A < |z.re| ∧ 2 < |z.re| := by
      have ht := Complex.abs_re_le_norm (xy x v-z)
      rw [Complex.sub_re,xy_re] at ht
      rw [mem_closedBall,dist_comm,dist_eq_norm,abs_of_pos hs] at hz
      constructor <;> linarith [abs_sub_abs_le_abs_sub x z.re, hh.trans_le (min_le_right _ _)]
    have he : dev q r x s = 0 := by
      funext v
      have hg : circleAverage (green q r) (xy x v) s = profile q r x v := by
        apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
        exact fun z hz => green_harmonic hb.radius
          (fun h => (hh' v z hz).1.not_ge ((Complex.abs_re_le_norm z).trans (hA z h)))
      have hs' : circleAverage slitGreen (xy x v) s = G x v := by
        apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
        exact fun z hz => slit_harmonic (fun h => (hh' v z hz).2.not_ge h.2)
      have hr : (∫ θ in -π..π, angular (profile q r) x s v θ) = 2*π*profile q r x v :=
        (angular_avg _ _ _ _).trans (by rw [hg])
      have hR : (∫ θ in -π..π, angular G x s v θ) = 2*π*G x v :=
        (angular_avg _ _ _ _).trans (by rw [hs'])
      rw [dev,hr,hR,sub_self,sub_self,sub_self];rfl
    have h := (hb.dev_int x s).2
    simp only [he, Pi.zero_apply, integral_zero] at h
    refine ⟨s,⟨hs,hh.trans_le (min_le_left _ _)⟩,?_⟩
    unfold w
    linarith
  have h₁ : ConvexOn ℝ (Icc a u) w := convex_from_projected hc (by
    intro x hx δ hδ
    obtain ⟨s,hs,he⟩ := H x hx δ hδ
    exact ⟨s,hs,he.le⟩)
  have h₂ : ConvexOn ℝ (Icc a u) (fun x => -w x) := convex_from_projected hc.neg (by
    intro x hx δ hδ
    obtain ⟨s,hs,he⟩ := H x hx δ hδ
    refine ⟨s,hs,?_⟩
    rw [projectedAvg,intervalIntegral.integral_neg,mul_neg,he];exact le_rfl)
  have hmid (f : ℝ → ℝ) (h : ConvexOn ℝ (Icc a u) f) : 2 * f ((a+u)/2) ≤ f a + f u := by
    have hh := h.2 (left_mem_Icc.mpr hau) (right_mem_Icc.mpr hau) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul,show (1:ℝ)/2*a+1/2*u=(a+u)/2 by ring] at hh
    linarith
  exact le_antisymm (hmid _ h₁) (by
    change w a + w u ≤ 2*w _
    linarith [hmid _ h₂])

lemma Balanced.W_outside (hb : Balanced q r) : ∃ B > 0, ∀ x, B ≤ |x| → W (profile q r) x = 0 := by
  obtain ⟨B,hB,h⟩ := hb.outer_affine
  refine ⟨B,hB,?_⟩
  intro x hx
  let w := W (profile q r)
  rcases le_abs.mp hx with hx|hx
  · have hh : Tendsto w atTop (𝓝 0) := hb.W_zero.mono_left IsOrderBornology.atTop_le_cobounded
    have hu : Tendsto (fun u : ℝ => (x+u)/2) atTop atTop := by
      apply Filter.tendsto_atTop.2
      intro b;filter_upwards [eventually_ge_atTop (2*b-x)] with t ht;linarith
    have h1 := (hh.comp hu).const_mul (2:ℝ)
    have h2 := hh.const_add (w x)
    have he : (fun t => 2*w ((x+t)/2)) =ᶠ[atTop] (fun t => w x+w t) := by
      filter_upwards [eventually_ge_atTop x] with t ht
      exact h x t ht (fun z hz => (hx.trans hz.1).trans (le_abs_self z))
    exact (by simpa [w] using (tendsto_nhds_unique_of_eventuallyEq h1 h2 he).symm)
  · have hh : Tendsto w atBot (𝓝 0) := hb.W_zero.mono_left IsOrderBornology.atBot_le_cobounded
    have hu : Tendsto (fun u : ℝ => (u+x)/2) atBot atBot := by
      apply tendsto_atBot.2
      intro b;filter_upwards [eventually_le_atBot (2*b-x)] with t ht;linarith
    have h1 := (hh.comp hu).const_mul (2:ℝ)
    have h2 := hh.add_const (w x)
    have he : (fun t => 2*w ((t+x)/2)) =ᶠ[atBot] (fun t => w t+w x) := by
      filter_upwards [eventually_le_atBot x] with t ht
      exact h t x ht (fun z hz => by linarith [hz.2,neg_le_abs z])
    exact (by simpa [w] using (tendsto_nhds_unique_of_eventuallyEq h1 h2 he).symm)

theorem Balanced.H_tail (hb : Balanced q r) (p : ℝ) :
    ∃ K > 0, ∀ x s, K + Real.exp (s+1) ≤ |x| → H (profile q r) p x s = - W (profile q r) p := by
  obtain ⟨B,hB,h⟩ := hb.W_outside
  obtain ⟨D,hD,hd⟩ := hb.decay
  refine ⟨B+D+1,by positivity,?_⟩
  intro x s hx
  have hw := h x (by linarith [exp_pos (s+1)])
  have he : (fun y => hinge (profile q r) G x y s) = fun _ => 0 := by
    funext y
    have hu : |x| ≤ exp (G x y) + 1 := by
      exact (show |x| ≤ ‖xy x y‖ by simpa using Complex.abs_re_le_norm (xy x y)).trans
        (radial_slit _)
    have hg : s+1 ≤ G x y := exp_le_exp.mp (by linarith)
    have hh : D/(1+x^2+y^2) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [exp_pos (s+1),sq_abs x,sq_nonneg (|x|-1)]
    have hf := (abs_le.mp ((hd x y).trans hh)).1
    rw [hinge,max_eq_right (by linarith : s - profile q r x y ≤ 0),
      max_eq_right (by linarith : s-G x y ≤ 0),sub_self]
  rw [H,he,integral_zero,deficit,hw,sub_zero,zero_sub]
#print axioms Balanced.W_outside
#print axioms Balanced.H_tail
end Split509
