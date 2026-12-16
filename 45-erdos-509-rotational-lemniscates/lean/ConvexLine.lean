import Normalized
import Mathlib.Analysis.Convex.Deriv
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}

variable {R : ℝ → ℝ} {δ : ℝ}

lemma Balanced.clipped_upper (h : Balanced q r) (hs : StarInput (profile q r) p) (x u : ℝ) :
    (∫ t, clippedDiff (profile q r) x u t) ≤ W (profile q r) p := by
  have he : clippedDiff (profile q r) x u = fun t =>
      profile q r x t - G x t + hinge (profile q r) G x t u := by
    funext t
    unfold clippedDiff hinge
    grind
  have hi : Integrable (fun t => hinge (profile q r) G x t u) := by
    refine (hs.integrable x).norm.mono' ?_ (Eventually.of_forall fun _ => hinge_abs _ _ _ _)
    have hc := prof_cont h.radius q x
    have hg := G_cont x
    have hc' : Continuous (fun t => hinge (profile q r) G x t u) := by unfold hinge; fun_prop
    exact hc'.aestronglyMeasurable
  rw [he,integral_add (hs.integrable x) hi]
  exact add_le_of_le_sub_left (hinge_bound h.degree h.radius hs x u)

def segSlope (R : ℝ → ℝ) (δ : ℝ) (n : ℕ) :=
  (R ((n+1:ℝ)*δ) - R (n*δ)) / δ

def polygon (R : ℝ → ℝ) (δ : ℝ) : ℕ → ℝ → ℝ
  | 0, t => segSlope R δ 0 * t
  | n+1, t => polygon R δ n t +
      (segSlope R δ (n+1) - segSlope R δ n) * (max t ((n+1:ℝ)*δ) - (n+1:ℝ)*δ)

lemma segSlope_pos (hδ : 0 < δ) (hm : MonotoneOn R (Ici 0)) (n : ℕ) :
    0 ≤ segSlope R δ n :=
  div_nonneg (sub_nonneg.mpr (hm (show (0:ℝ) ≤ n*δ by positivity)
    (show (0:ℝ) ≤ (n+1:ℝ)*δ by positivity) (by linarith))) hδ.le

lemma segSlope_le (hδ : 0 < δ) (hl : ∀ s t : ℝ, 0 ≤ s → s ≤ t → R t - R s ≤ a*(t-s))
    (n : ℕ) : segSlope R δ n ≤ a := by
  rw [segSlope,div_le_iff₀ hδ]
  linarith [hl (n*δ) ((n+1:ℝ)*δ) (by positivity) (by linarith)]

lemma segSlope_mono (hδ : 0 < δ) (hc : ConvexOn ℝ (Ici 0) R) (n : ℕ) :
    segSlope R δ n ≤ segSlope R δ (n+1) := by
  have hh := hc.slope_mono_adjacent (show (0:ℝ) ≤ n*δ by positivity)
    (show (0:ℝ) ≤ (n+1+1:ℝ)*δ by positivity) (y:=(n+1:ℝ)*δ) (by linarith) (by linarith)
  rw [show (n+1:ℝ)*δ - n*δ = δ by ring, show (n+1+1:ℝ)*δ - (n+1:ℝ)*δ = δ by ring] at hh
  simpa only [segSlope,Nat.cast_succ] using hh

lemma polygon_tail (hδ : 0 < δ) (n : ℕ) (t : ℝ) (ht : n*δ ≤ t) :
    polygon R δ n t = R (n*δ) - R 0 + segSlope R δ n * (t - n*δ) := by
  induction n with
  | zero => simp [polygon]
  | succ n ih =>
    rw [Nat.cast_succ] at ht
    have hu : segSlope R δ n * δ = R ((n+1:ℝ)*δ) - R (n*δ) :=
      div_mul_cancel₀ _ hδ.ne'
    rw [polygon, ih (by linarith),max_eq_left ht,Nat.cast_succ]
    linarith

lemma polygon_bound (hδ : 0 < δ) (hc : ConvexOn ℝ (Ici 0) R) (hm : MonotoneOn R (Ici 0))
    (n : ℕ) (s t : ℝ) : |polygon R δ n s - polygon R δ n t| ≤ segSlope R δ n * |s-t| := by
  induction n with
  | zero => rw [polygon,polygon,←mul_sub,abs_mul,abs_of_nonneg (segSlope_pos hδ hm 0)]
  | succ n ih =>
    rw [polygon,polygon,add_sub_add_comm,←mul_sub,sub_sub_sub_cancel_right]
    refine (abs_add_le _ _).trans ?_
    have h := sub_nonneg.mpr (segSlope_mono hδ hc n)
    rw [abs_mul,abs_of_nonneg h]
    linarith [mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs s t ((n+1:ℝ)*δ)) h]

lemma polygon_segment (hδ : 0 < δ) (hm : MonotoneOn R (Ici 0))
    (hl : ∀ s t : ℝ, 0 ≤ s → s ≤ t → R t - R s ≤ a*(t-s))
    (n : ℕ) (t : ℝ) (h1 : n*δ ≤ t) (h2 : t ≤ (n+1:ℝ)*δ) :
    |polygon R δ n t - (R t - R 0)| ≤ a*δ := by
  have ha := (segSlope_pos hδ hm n).trans (segSlope_le hδ hl n)
  have hn : (0:ℝ) ≤ n*δ := by positivity
  have ht := hn.trans h1
  rw [polygon_tail hδ n t h1,abs_le]
  have h3 := hl (n*δ) t hn h1
  have h4 := hm hn ht h1
  have h5 := mul_le_mul_of_nonneg_left (show t - n*δ ≤ δ by linarith) ha
  have h6 := mul_le_mul_of_nonneg_right (segSlope_le hδ hl n) (sub_nonneg.mpr h1)
  have h7 := mul_nonneg (segSlope_pos hδ hm n) (sub_nonneg.mpr h1)
  constructor <;> linarith

lemma polygon_error (hδ : 0 < δ) (hm : MonotoneOn R (Ici 0))
    (hl : ∀ s t : ℝ, 0 ≤ s → s ≤ t → R t - R s ≤ a*(t-s))
    (n : ℕ) (t : ℝ) (h1 : 0 ≤ t) (h2 : t ≤ (n+1:ℝ)*δ) :
    |polygon R δ n t - (R t - R 0)| ≤ a*δ := by
  induction n with
  | zero => exact polygon_segment hδ hm hl _ t (by simpa) h2
  | succ n ih =>
    rcases le_total t ((n+1:ℝ)*δ) with hh|hh
    · rw [polygon,max_eq_right hh,sub_self,mul_zero,add_zero]
      exact ih hh
    · exact polygon_segment hδ hm hl _ t (by rwa [Nat.cast_succ]) h2

lemma polygon_cont (R : ℝ → ℝ) (δ : ℝ) (n : ℕ) : Continuous (polygon R δ n) := by
  induction n with
  | zero =>
    rw [show polygon R δ 0 = fun t => segSlope R δ 0 * t by funext t;rw [polygon]]
    fun_prop
  | succ n ih =>
    have he : polygon R δ (n+1) = fun t => polygon R δ n t +
      (segSlope R δ (n+1) - segSlope R δ n) * (max t ((n+1:ℝ)*δ) - (n+1:ℝ)*δ) := by
      funext t;rw [polygon]
    rw [he];fun_prop

lemma polygon_limit (hm : MonotoneOn R (Ici 0))
    (hl : ∀ s t : ℝ, 0 ≤ s → s ≤ t → R t - R s ≤ a*(t-s))
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => polygon R (1/(n+1:ℝ)) ((n+1)^2) t) atTop (𝓝 (R t - R 0)) := by
  have hh : Tendsto (fun n : ℕ => a * (1/(n+1:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=a)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hh.eventually (gt_mem_nhds he),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop t)] with n hn hn'
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (polygon_error (by positivity) hm hl _ t ht ?_) hn
  push_cast
  field_simp
  nlinarith

def sliceDiff (q : ℂ[X]) (r x : ℝ) (R : ℝ → ℝ) (t : ℝ) := R (profile q r x t) - R (G x t)

lemma Balanced.polygon_int (h : Balanced q r) (x : ℝ) (hδ : 0 < δ)
    (hc : ConvexOn ℝ (Ici 0) R) (hm : MonotoneOn R (Ici 0)) (n : ℕ) :
    Integrable (sliceDiff q r x (polygon R δ n)) := by
  refine ((h.integrable x).norm.const_mul (segSlope R δ n)).mono' ?_
    (Eventually.of_forall fun t => polygon_bound hδ hc hm n _ _)
  exact (((polygon_cont R δ n).comp (prof_cont h.radius q x)).sub
    ((polygon_cont R δ n).comp (G_cont x))).aestronglyMeasurable

lemma Balanced.polygon_star (h : Balanced q r) (hs : StarInput (profile q r) p) (x : ℝ)
    (hδ : 0 < δ) (hc : ConvexOn ℝ (Ici 0) R) (hm : MonotoneOn R (Ici 0)) (n : ℕ) :
    (∫ t, sliceDiff q r x (polygon R δ n) t) ≤ segSlope R δ n * W (profile q r) p := by
  induction n with
  | zero =>
    simp only [sliceDiff,polygon,←mul_sub,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hs.maximum x) (segSlope_pos hδ hm _)
  | succ n ih =>
    let k := segSlope R δ (n+1) - segSlope R δ n
    let u := (n+1:ℝ)*δ
    have he : sliceDiff q r x (polygon R δ (n+1)) = fun t =>
      sliceDiff q r x (polygon R δ n) t + k * clippedDiff (profile q r) x u t := by
      funext t
      simp only [sliceDiff,polygon,clippedDiff,k,u]
      ring
    rw [he,integral_add (h.polygon_int x hδ hc hm n)
      ((h.clipped_int x u).const_mul k), integral_const_mul]
    have hk : 0 ≤ k := sub_nonneg.mpr (segSlope_mono hδ hc n)
    have hh := mul_le_mul_of_nonneg_left (h.clipped_upper hs x u) hk
    unfold k at *
    linarith

theorem Balanced.convex_line (h : Balanced q r) (hs : StarInput (profile q r) p) (x : ℝ)
    {R : ℝ → ℝ} {a : ℝ} (hc : ConvexOn ℝ (Ici 0) R) (hm : MonotoneOn R (Ici 0))
    (hl : ∀ s t : ℝ, 0 ≤ s → s ≤ t → R t - R s ≤ a*(t-s)) :
    (∫ y, R (profile q r x y) - R (G x y)) ≤ W (profile q r) p * a := by
  let f (n : ℕ) := polygon R (1/(n+1:ℝ)) ((n+1)^2)
  have he : Tendsto (fun n : ℕ => ∫ y, sliceDiff q r x (f n) y) atTop
      (𝓝 (∫ y, R (profile q r x y) - R (G x y))) := by
    refine tendsto_integral_of_dominated_convergence (fun y => a * |profile q r x y - G x y|)
      (fun n => (h.polygon_int x (by positivity) hc hm _).aestronglyMeasurable)
      ((hs.integrable x).norm.const_mul a) ?_ ?_
    · intro n
      filter_upwards with y
      exact (polygon_bound (by positivity) hc hm _ _ _).trans
        (mul_le_mul_of_nonneg_right (segSlope_le (by positivity) hl _) (abs_nonneg _))
    filter_upwards with y
    have hp := prof_nn h.degree h.radius x y
    have hg : 0 ≤ G x y := slit_nonneg _
    have ht := (polygon_limit hm hl _ hp).sub (polygon_limit hm hl _ hg)
    rw [sub_sub_sub_cancel_right] at ht
    exact ht
  apply le_of_tendsto he
  filter_upwards with n
  rw [mul_comm (W _ p)]
  exact (h.polygon_star hs x (by positivity) hc hm _).trans
    (mul_le_mul_of_nonneg_right (segSlope_le (by positivity) hl _) hs.positive.le)
#print axioms Balanced.convex_line
end Split509
