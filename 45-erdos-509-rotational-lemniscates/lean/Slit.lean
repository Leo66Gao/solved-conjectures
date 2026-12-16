import Lemniscate
import Mathlib.Analysis.SpecialFunctions.Arcosh

open Filter Set Metric Topology InnerProductSpace
noncomputable section
namespace Split509

/-- Confocal ellipses with foci ±2. -/
def major (z : ℂ) := (‖z+2‖ + ‖z-2‖) / 4
def slitGreen (z : ℂ) := Real.arcosh (major z)
def slit : Set ℂ := {z | z.im = 0 ∧ |z.re| ≤ 2}

theorem major_ge (z : ℂ) : 1 ≤ major z := by
  have h := norm_sub_le (z+2) (z-2)
  rw [show z+2-(z-2) = 4 by ring] at h
  norm_num at h
  unfold major
  linarith

theorem major_eq (z : ℂ) : major z = 1 ↔ z ∈ slit := by
  constructor
  · intro h
    unfold major at h
    have hu := Complex.abs_re_le_norm (z+2)
    have hv := Complex.abs_re_le_norm (z-2)
    norm_num [abs_le] at hu hv
    have he : ‖z+2‖ = z.re+2 := by linarith
    have hn := Complex.sq_norm (z+2)
    rw [he,Complex.normSq_apply] at hn
    norm_num at hn
    exact ⟨by nlinarith,abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨him,hr⟩
    rw [abs_le] at hr
    have he : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
    unfold major
    rw [he,show (z.re : ℂ)+2 = ((z.re+2 : ℝ) : ℂ) by push_cast; rfl,
      show (z.re : ℂ)-2 = ((z.re-2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ z.re+2),abs_of_nonpos (by linarith : z.re-2 ≤ 0)]
    ring

theorem slit_zero (z : ℂ) : slitGreen z = 0 ↔ z ∈ slit :=
  (Real.arcosh_eq_zero_iff (major_ge z)).trans (major_eq z)

theorem slit_nonneg (z : ℂ) : 0 ≤ slitGreen z := Real.arcosh_nonneg (major_ge z)

theorem slit_continuous : Continuous slitGreen := by
  have hc : Continuous major := by unfold major; fun_prop
  exact Real.continuousOn_arcosh.comp_continuous hc (fun z => major_ge z)

/-- Algebraic inversion of z = w + 1/w on the outside of the unit disk. -/
theorem slit_formula {w z : ℂ} (hw : 1 ≤ ‖w‖) (hz : z*w = w^2+1) :
    slitGreen z = Real.log ‖w‖ := by
  have hp : 0 < ‖w‖ := by linarith
  have h1 : ‖z+2‖*‖w‖ = ‖w+1‖^2 := by
    rw [← norm_mul,← norm_pow, add_mul,hz]; congr 1; ring
  have h2 : ‖z-2‖*‖w‖ = ‖w-1‖^2 := by
    rw [← norm_mul,← norm_pow, sub_mul,hz]; congr 1; ring
  have ht := parallelogram_law_with_norm ℝ w 1
  rw [norm_one] at ht
  have he : major z = Real.cosh (Real.log ‖w‖) := by
    rw [major,Real.cosh_eq, Real.exp_neg,Real.exp_log hp]
    field_simp
    linarith
  rw [slitGreen,he,Real.arcosh_cosh (Real.log_nonneg hw)]

lemma outside_branch {z : ℂ} (hz : z ∉ slit) :
    ∃ d : ℂ, d^2 = z^2-4 ∧ 1 < ‖(z+d)/2‖ := by
  have hlt : ∀ d : ℂ, d^2 = z^2-4 → 1 ≤ ‖(z+d)/2‖ → 1 < ‖(z+d)/2‖ := by
    intro d hd hw
    apply lt_of_le_of_ne hw
    intro he
    have hf := slit_formula hw (z := z) (by linear_combination -hd / 4)
    apply hz
    rw [← slit_zero,hf,← he,Real.log_one]
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (z^2-4) (by norm_num : 0 < 2)
  by_cases hw : 1 ≤ ‖(z+d)/2‖
  · exact ⟨d,hd,hlt d hd hw⟩
  have hm : ((z+d)/2)*((z+ -d)/2) = 1 := by linear_combination -hd / 4
  have hm' := congrArg norm hm
  rw [norm_mul,norm_one] at hm'
  have hv : 1 ≤ ‖(z+ -d)/2‖ := by
    by_contra! h
    have h' := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg ((z+d)/2))
      (lt_of_not_ge hw) h.le
    linarith
  have hd' : (-d)^2 = z^2-4 := by rw [neg_sq,hd]
  exact ⟨-d,hd',hlt _ hd' hv⟩

/-- Local holomorphic branch, normalized at the given point. The log in
    the square-root construction is taken near 1, including on the left ray. -/
theorem slit_harmonic {z : ℂ} (hz : z ∉ slit) : HarmonicAt slitGreen z := by
  obtain ⟨d,hd,hw⟩ := outside_branch hz
  have hne : z^2-4 ≠ 0 := by
    intro he
    have hd0 : d = 0 := by apply sq_eq_zero_iff.mp; rw [hd,he]
    rw [hd0,add_zero,norm_div] at hw
    have he' : ‖z‖^2 = 4 := by rw [← norm_pow,sub_eq_zero.mp he]; norm_num
    norm_num at hw
    nlinarith
  let R := fun u : ℂ => (u^2-4)/(z^2-4)
  have he : R z = 1 := div_self hne
  have ha : AnalyticAt ℂ R z := by unfold R; fun_prop
  have hl := ha.clog (he.symm ▸ Complex.one_mem_slitPlane)
  let D := fun u => d * Complex.exp (Complex.log (R u) / 2)
  let W := fun u : ℂ => (u + D u)/2
  have hD : AnalyticAt ℂ D z := by
    exact analyticAt_const.mul (hl.div_const.cexp)
  have hW : AnalyticAt ℂ W z := (analyticAt_id.add hD).div_const
  have h0 : 1 < ‖W z‖ := by simpa [W,D,he] using hw
  have hw0 : W z ≠ 0 := norm_pos_iff.mp (by linarith)
  apply (harmonicAt_congr_nhds (f₁ := slitGreen) _).mpr (hW.harmonicAt_log_norm hw0)
  filter_upwards [hW.continuousAt.norm.eventually (lt_mem_nhds h0),
    ha.continuousAt.eventually_ne (show R z ≠ 0 by rw [he]; norm_num)] with u hu hur
  have hu' : 1 < ‖W u‖ := hu
  have hsq : D u ^ 2 = u^2-4 := by
    unfold D
    rw [mul_pow,hd,pow_two (Complex.exp _),← Complex.exp_add,add_halves,Complex.exp_log hur]
    unfold R
    field_simp
  apply slit_formula hu'.le
  unfold W
  linear_combination -hsq / 4

theorem slit_mean {z : ℂ} {ρ : ℝ} (h : |ρ| < |z.im|) :
    Real.circleAverage slitGreen z ρ = slitGreen z := by
  apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
  intro u hu
  apply slit_harmonic
  intro hm
  have him := Complex.abs_im_le_norm (z-u)
  rw [Complex.sub_im,hm.1,sub_zero] at him
  rw [mem_closedBall,dist_eq_norm'] at hu
  linarith

end Split509
