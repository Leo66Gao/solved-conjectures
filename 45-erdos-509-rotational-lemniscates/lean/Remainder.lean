import Analysis
import Transplant

open Set Metric Filter Topology MeasureTheory
noncomputable section
namespace Split509

/-- Primitives in (8). Values at isolated exceptional points use Lean's
    total integral convention and do not enter any area or line integral. -/
def P (p x s : ℝ) :=
  s - ∫ u in Ioi s, ((deriv (F p x) u)^2 - 1)
def D (p x : ℝ) := -P p x 0
def Q (p x s : ℝ) :=
  -(∫ u in Ioi s, 2 * deriv (F p x) u * deriv (fun v => F p v u) x -
    deriv (fun v => P p v u) x)

/-- Use the same one-sided x trace for both terms at the seam.
    The two possible values of their difference agree by match_J. -/
def remainder (p x s : ℝ) :=
  (derivWithin (fun v => F p v s) (Ici x) x)^2 -
    derivWithin (fun v => Q p v s) (Ici x) x

def density (j : ℝ → ℝ) := deriv (deriv j)
def plusSlope (j : ℝ → ℝ) (s : ℝ) := derivWithin j (Ici s) s
def minusSlope (j : ℝ → ℝ) (s : ℝ) :=
  if s = 0 then plusSlope j 0 else derivWithin j (Iic s) s
def jump (j : ℝ → ℝ) (a : ℝ) := plusSlope j a - minusSlope j a

/-- Actual measure with both its absolutely continuous and singular parts. -/
def curvature (j : ℝ → ℝ) (a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun u => ENNReal.ofReal (density j u)) +
    ENNReal.ofReal (jump j a) • Measure.dirac a

/-- One-sided regularity sufficient for (10). No integral representation
    or mass identity is a field. -/
structure RegularSlice (j : ℝ → ℝ) (a : ℝ) : Prop where
  seam : 0 ≤ a
  measurable : Measurable (density j)
  positive : ∀ᵐ u ∂volume.restrict (Ioi 0), 0 ≤ density j u
  atom : 0 ≤ jump j a
  area : IntegrableOn (density j) (Ioi 0)
  first : IntegrableOn (fun u => u*density j u) (Ioi 0)
  continuous : ContinuousOn j (Ici 0)
  lower : ContinuousOn (minusSlope j) (Icc 0 a)
  upper : ContinuousOn (plusSlope j) (Ici a)
  left : ∀ u ∈ Ioo 0 a, HasDerivAt j (minusSlope j u) u ∧
                        HasDerivAt (minusSlope j) (density j u) u
  right : ∀ u ∈ Ioi a, HasDerivAt j (plusSlope j u) u ∧
                       HasDerivAt (plusSlope j) (density j u) u
  decay : Tendsto j atTop (𝓝 0)
  slope : Tendsto (plusSlope j) atTop (𝓝 0)
  weighted : Tendsto (fun u => u*plusSlope j u) atTop (𝓝 0)

namespace RegularSlice
variable {j : ℝ → ℝ} {a s : ℝ} (h : RegularSlice j a)
include h

theorem integrate {f : ℝ → ℝ} (hi : IntegrableOn (fun u => f u * density j u) (Ioi 0)) :
    Integrable f (curvature j a) ∧ (∫ u, f u ∂curvature j a) =
      (∫ u in Ioi 0, f u*density j u) + f a * jump j a := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let w := fun u => ENNReal.ofReal (density j u)
  have hw : Measurable w := h.measurable.ennreal_ofReal
  have hf : ∀ᵐ u ∂μ, w u < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hd : Integrable f (μ.withDensity w) := by
    rw [integrable_withDensity_iff hw hf]
    refine Integrable.congr hi ?_
    filter_upwards [h.positive] with u hu
    simp [w, ENNReal.toReal_ofReal hu]
  have ha : Integrable f (ENNReal.ofReal (jump j a) • Measure.dirac a) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨hd.add_measure ha,?_⟩
  rw [curvature,integral_add_measure hd ha,integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal h.atom,smul_eq_mul,mul_comm (jump j a),
    integral_withDensity_eq_integral_toReal_smul hw hf]
  congr 1
  apply integral_congr_ae
  filter_upwards [h.positive] with u hu
  simp [w,ENNReal.toReal_ofReal hu,mul_comm]

theorem finite : IsFiniteMeasure (curvature j a) := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
  exact (h.integrate (f := fun _ => 1) (by simpa using h.area)).1

theorem mass : (curvature j a).real univ = -plusSlope j 0 := by
  have he := (h.integrate (f := fun _ => 1) (by simpa using h.area)).2
  simp only [integral_const,smul_eq_mul,mul_one,one_mul] at he
  have ht := jump_integral h.seam h.lower (h.upper a self_mem_Ici)
    (fun u hu => (h.left u hu).2) (fun u hu => (h.right u hu).2) h.area h.slope
  rw [he,jump,ht]
  simp [minusSlope]

lemma moment_tail (s : ℝ) : Tendsto (moment j (plusSlope j) s) atTop (𝓝 0) := by
  have ht := (h.weighted.sub (h.slope.const_mul s)).sub h.decay
  simp only [mul_zero,sub_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun u => by simp [moment,sub_mul]

lemma weighted_int (hs : 0 ≤ s) :
    IntegrableOn (fun u => (u-s)*density j u) (Ioi s) := by
  simp_rw [sub_mul]
  exact (h.first.sub (h.area.const_mul _)).mono_set (Ioi_subset_Ioi hs)

theorem representation (hs : 0 ≤ s) :
    Integrable (fun u => max (u-s) 0) (curvature j a) ∧
      (∫ u, max (u-s) 0 ∂curvature j a) = j s := by
  have hs' : Ioi s ∩ Ioi 0 = Ioi s := inter_eq_self_of_subset_left (Ioi_subset_Ioi hs)
  have he : (fun u => max (u-s) 0 * density j u) =
      (Ioi s).indicator (fun u => (u-s)*density j u) := by
    funext u
    by_cases hlt : s < u
    · rw [indicator_of_mem (mem_Ioi.mpr hlt),max_eq_left (sub_nonneg.mpr hlt.le)]
    · rw [indicator_of_notMem (show u ∉ Ioi s from hlt),
        max_eq_right (sub_nonpos.mpr (le_of_not_gt hlt)),zero_mul]
  obtain ⟨hi,hj⟩ := h.integrate (f := fun u => max (u-s) 0)
    (by rw [he,integrableOn_indicator_iff measurableSet_Ioi,hs']; exact h.weighted_int hs)
  refine ⟨hi,?_⟩
  rw [hj,he,setIntegral_indicator measurableSet_Ioi,inter_comm,hs']
  have hu : ContinuousOn (moment j (plusSlope j) s) (Ici a) :=
    ((continuousOn_id.sub continuousOn_const).mul h.upper).sub
      (h.continuous.mono (Ici_subset_Ici.mpr h.seam))
  rcases le_total s a with hl|hl
  · rw [max_eq_left (sub_nonneg.mpr hl),jump]
    symm
    apply remainder_below hl _ (hu a self_mem_Ici)
      (fun u h' => h.left u ⟨hs.trans_lt h'.1,h'.2⟩) h.right
      (h.weighted_int hs) (h.moment_tail s)
    exact ((continuousOn_id.sub continuousOn_const).mul
      (h.lower.mono (Icc_subset_Icc hs le_rfl))).sub
      (h.continuous.mono (fun _ hx => hs.trans hx.1))
  · rw [max_eq_right (sub_nonpos.mpr hl),zero_mul,add_zero]
    exact (remainder_above ((hu s hl).mono (Ici_subset_Ici.mpr hl))
      (fun u h' => h.right u (hl.trans_lt h')) (h.weighted_int hs) (h.moment_tail s)).symm

end RegularSlice
end Split509
