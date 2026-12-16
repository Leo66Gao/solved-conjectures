import Quadratic
import WeakGreen
import Mathlib.Analysis.Convex.Deriv
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}


lemma convex_core_lip {A B D M : ℝ} {w : ℝ → ℝ} (hc : ConvexOn ℝ (Icc A B) w)
    (hd : 0 < D) (hm : ∀ t ∈ Icc A B, |w t - v| ≤ M)
    (x y : ℝ) (hx : x ∈ Icc (A+D) (B-D)) (hy : y ∈ Icc (A+D) (B-D)) :
    |w x - w y| ≤ (2*M/D)*|x-y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm,abs_sub_comm x y]
    exact this y x hy hx (le_of_not_ge h)
  rcases h.eq_or_lt with he|he
  · simp [he]
  have h1 : x-D ∈ Icc A B := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have h2 : x ∈ Icc A B := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have h3 : y ∈ Icc A B := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have h4 : y+D ∈ Icc A B := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hp := sub_pos.mpr he
  have h5 := hc.slope_mono_adjacent h1 h3 (by linarith : x-D < x) he
  have h6 := hc.slope_mono_adjacent h2 h4 he (by linarith : y < y+D)
  rw [show x - (x-D) = D by ring] at h5
  rw [show y+D-y = D by ring] at h6
  have h7 : -(2*M/D) ≤ (w y - w x)/(y-x) := by
    refine le_trans ?_ h5
    rw [←neg_div,div_le_div_iff_of_pos_right hd]
    linarith [(abs_le.mp (hm _ h1)).2,(abs_le.mp (hm _ h2)).1]
  have h8 : (w y - w x)/(y-x) ≤ 2*M/D := by
    refine le_trans h6 ((div_le_div_iff_of_pos_right hd).mpr ?_)
    linarith [(abs_le.mp (hm _ h3)).1,(abs_le.mp (hm _ h4)).2]
  rw [abs_sub_comm x y,abs_of_pos hp,abs_sub_comm (w x),abs_le]
  exact ⟨by linarith [(le_div_iff₀ hp).mp h7],(div_le_iff₀ hp).mp h8⟩

lemma Balanced.W_lip (hb : Balanced q r) (hs : StarInput (profile q r) p) (hp : -2 < p)
    (hp' : p < 2) :
    ∃ C>0, ∃ d>0, ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ x y, |x-p| ≤ δ → |y-p| ≤ δ →
      |W (profile q r) x - W (profile q r) y| ≤ C * δ * |x-y| := by
  obtain ⟨B,hB,he⟩ := hb.quadratic hp hp' hs
  obtain ⟨D,hD,hf⟩ := nhds_basis_closedBall.eventually_iff.mp he
  let R := (|p|+2)/2
  have ht : |p| < 2 := abs_lt.mpr ⟨hp,hp'⟩
  have hR : |p| < R := by unfold R;linarith
  have hR' : R < 2 := by unfold R;linarith
  have hR0 : 0 < R := (abs_nonneg _).trans_lt hR
  let A := √(4-R^2)
  have hc : 0 < 4-R^2 := by nlinarith
  have hA : 0 < A := sqrt_pos.mpr hc
  let K := 8/A
  have hK : 0 < K := by unfold K; positivity
  let V := W (profile q r)
  let f (z : ℝ) := V z + K*(z-p)^2
  refine ⟨8*(B+K)+2*K,by positivity,min (D/2) ((R-|p|)/2),lt_min (by positivity) (by linarith),?_⟩
  intro δ hδ h x y hx hy
  have h1 := h.trans (min_le_left _ _)
  have h2 := h.trans (min_le_right _ _)
  let E := Icc (p-2*δ) (p+2*δ)
  have ht (t : ℝ) (ht : t ∈ E) : |t-p| ≤ 2*δ :=
    abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hv : ConvexOn ℝ E f := hb.semi hA (by
    intro t ht'
    unfold A
    rw [sq_sqrt hc.le]
    have hu : |t| ≤ R := by linarith [ht _ ht',abs_sub_abs_le_abs_sub t p]
    linarith [sq_le_sq.mpr (hu.trans (le_abs_self R))]) p
  have hm (t : ℝ) (ht' : t ∈ E) : |f t - V p| ≤ (B+K)*(2*δ)^2 := by
    have hu := (hf (x:=t) (by rw [Metric.mem_closedBall,Real.dist_eq];linarith [ht _ ht'])).1
    have hu' : |V p - V t| ≤ B*(t-p)^2 := hu
    have hh := mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((ht t ht').trans (le_abs_self _))) (add_pos hB hK).le
    rw [abs_le]
    unfold f
    constructor <;> linarith [mul_nonneg hK.le (sq_nonneg (t-p)),(abs_le.mp hu').1,(abs_le.mp hu').2]
  have hxx : x ∈ Icc (p-2*δ+δ) (p+2*δ-δ) :=
    ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
  have hyy : y ∈ Icc (p-2*δ+δ) (p+2*δ-δ) :=
    ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩
  have hh := convex_core_lip hv hδ hm x y hxx hyy
  rw [show 2*((B+K)*(2*δ)^2)/δ = 8*(B+K)*δ by field_simp;ring] at hh
  have hq : |K*(x-p)^2-K*(y-p)^2| ≤ 2*K*δ*|x-y| := by
    rw [show K*(x-p)^2-K*(y-p)^2=K*((x-p)+(y-p))*(x-y) by ring, abs_mul,abs_mul,abs_of_pos hK]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add hx hy)) hK.le).trans (by linarith)) (abs_nonneg _)
  have h₀ : V x - V y = (f x - f y) - (K*(x-p)^2 - K*(y-p)^2) := by unfold f;ring
  change |V x - V y| ≤ _
  rw [h₀];linarith [abs_sub (f x-f y) (K*(x-p)^2-K*(y-p)^2)]
#print axioms Balanced.W_lip
end Split509
