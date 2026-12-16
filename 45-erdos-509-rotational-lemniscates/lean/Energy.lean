import Vertical
import Remainder

open Set Filter Topology MeasureTheory
noncomputable section
namespace Split509

abbrev Field2 := ℝ → ℝ → ℝ
abbrev plane := (volume : Measure ℝ).prod (volume : Measure ℝ)
def disk (R : ℝ) := {z : ℝ × ℝ | ‖xy z.1 z.2‖ < R}
def trial (g : Field2) (p : ℝ) : Field2 := fun x y => F p x (g x y)
def dotGrad (v h : Field2) (z : ℝ × ℝ) :=
  deriv (fun x => v x z.2) z.1 * deriv (fun x => h x z.2) z.1 +
  deriv (v z.1) z.2 * deriv (h z.1) z.2
def pairing (v h : Field2) (R : ℝ) := ∫ z in disk R, dotGrad v h z ∂plane
def residual (g : Field2) (p : ℝ) (z : ℝ × ℝ) :=
  remainder p z.1 (g z.1 z.2) - remainder p z.1 (G z.1 z.2)
def projected (g : Field2) (p x : ℝ) := D p x * density (deficit g p) x
def referenceEnergy (a R : ℝ) := 2*Real.pi*(Real.log R - Real.log a)

theorem exhaust {f : ℝ × ℝ → ℝ} (hi : Integrable f plane) :
    Tendsto (fun R => ∫ z in disk R, f z ∂plane) atTop (𝓝 (∫ z, f z ∂plane)) := by
  have hm (R : ℝ) : MeasurableSet (disk R) := by
    exact (isOpen_lt (show Continuous (fun z : ℝ × ℝ => ‖xy z.1 z.2‖) by
      unfold xy; fun_prop) continuous_const).measurableSet
  have hmono : Monotone disk := fun _ _ hab _ hz => lt_of_lt_of_le hz hab
  have hu : ⋃ R, disk R = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.mpr ?_
    exact ⟨‖xy z.1 z.2‖ + 1, lt_add_one (‖xy z.1 z.2‖)⟩
  have h := tendsto_setIntegral_of_monotone hm hmono (hi.integrableOn (s := ⋃ R, disk R))
  rwa [hu,setIntegral_univ] at h

theorem square_bound {v h : Field2} {R : ℝ}
    (hv : IntegrableOn (dotGrad v v) (disk R) plane)
    (hh : IntegrableOn (dotGrad h h) (disk R) plane)
    (hm : IntegrableOn (dotGrad v h) (disk R) plane) :
    2 * pairing v h R - pairing h h R ≤ pairing v v R := by
  unfold pairing
  rw [← integral_const_mul, ← integral_sub (hm.const_mul 2) hh]
  apply integral_mono ((hm.const_mul 2).sub hh) hv
  intro z
  change 2 * dotGrad v h z - dotGrad h h z ≤ dotGrad v v z
  unfold dotGrad
  nlinarith [sq_nonneg (deriv (fun x => v x z.2) z.1 - deriv (fun x => h x z.2) z.1),
    sq_nonneg (deriv (v z.1) z.2 - deriv (h z.1) z.2)]

/-- Finite-radius identity and boundary asymptotics. Here c is the capacity
    in the original coordinates and c/r is its value after rescaling. -/
structure Planar (g : Field2) (p r c : ℝ) : Prop where
  balance : ∃ flux : ℝ → ℝ, Tendsto flux atTop (𝓝 0) ∧ ∀ᶠ R in atTop,
    pairing (trial g p) (trial g p) R - pairing (U p) (U p) R =
      (∫ z in disk R, residual g p z ∂plane) - (∫ x, projected g p x) + flux R
  slit : Tendsto (fun R => pairing (U p) (U p) R - referenceEnergy (ratio p) R) atTop (𝓝 0)
  auxiliary : ∃ h : Field2,
    (∀ᶠ R in atTop, IntegrableOn (dotGrad (trial g p) (trial g p)) (disk R) plane ∧
      IntegrableOn (dotGrad h h) (disk R) plane ∧
      IntegrableOn (dotGrad (trial g p) h) (disk R) plane) ∧
    Tendsto (fun R => pairing (trial g p) h R - referenceEnergy (ratio p) R) atTop (𝓝 0) ∧
    Tendsto (fun R => pairing h h R - referenceEnergy (c/r) R) atTop (𝓝 0)

theorem Planar.lower {g : Field2} {p r c : ℝ} (H : Planar g p r c)
    (hr : 0 < r) (hc : 0 < c) (ha : 0 < ratio p) (hi : Integrable (residual g p) plane) :
    2*Real.pi*Real.log (c/(r*ratio p)) ≤
      (∫ x, ∫ y, residual g p (x,y)) - ∫ x, projected g p x := by
  obtain ⟨flux,hf,he⟩ := H.balance
  obtain ⟨h,hint,hm,hh⟩ := H.auxiliary
  have hlow := (((hm.const_mul 2).sub hh).sub H.slit).add_const
    (2*Real.pi*Real.log (c/(r*ratio p)))
  have hupp := ((exhaust hi).sub_const (∫ x, projected g p x)).add hf
  simp only [mul_zero,sub_zero,zero_add,add_zero] at hlow hupp
  rw [← integral_prod _ hi]
  apply le_of_tendsto_of_tendsto hlow hupp
  filter_upwards [hint,he] with R hintR heR
  obtain ⟨hv,hh',hm'⟩ := hintR
  rw [← heR]
  unfold referenceEnergy
  rw [Real.log_div hc.ne' (mul_pos hr ha).ne',Real.log_mul hr.ne' ha.ne',
    Real.log_div hc.ne' hr.ne']
  linarith only [square_bound hv hh' hm']

end Split509
