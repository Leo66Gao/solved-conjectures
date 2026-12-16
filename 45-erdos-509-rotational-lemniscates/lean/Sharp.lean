import Erdos509

open Polynomial Real Set Metric Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace Erdos509


/-- A scaled, dyadic Chebyshev family, constructed by iteration. -/
lemma dyadic (a : ℝ) (k : ℕ) :
    ∃ f : ℂ[X], f.Monic ∧ f.natDegree ≠ 0 ∧
      ∀ x : ℝ, |x| ≤ 2*a → ∃ t : ℝ, f.eval (x : ℂ) = t ∧ |t| ≤ 2*a^(2^k : ℕ) := by
  induction k with
  | zero =>
    exact ⟨X,monic_X,by simp,fun x hx => ⟨x,by simp,by simpa using hx⟩⟩
  | succ k ih =>
    obtain ⟨f,hm,hn,h⟩ := ih
    let A := a^(2^k : ℕ)
    let g : ℂ[X] := X^2 - C ((2*A^2 : ℝ) : ℂ)
    have hg : g.Monic := monic_X_pow_sub_C _ (by decide)
    refine ⟨g.comp f,hg.comp hm hn,?_,?_⟩
    · rw [natDegree_comp,show g.natDegree = 2 from natDegree_X_pow_sub_C]
      exact mul_ne_zero (by decide) hn
    intro x hx
    obtain ⟨t,ht,hu⟩ := h x hx
    refine ⟨t^2 - 2*A^2,?_,?_⟩
    · rw [eval_comp,ht]
      simp [g]
    rw [pow_succ (2:ℕ) k,pow_mul]
    change |t^2 - 2*A^2| ≤ 2*A^2
    change |t| ≤ 2*A at hu
    exact abs_le.mpr ⟨by linarith [sq_nonneg t],by nlinarith [sq_abs t,abs_nonneg t]⟩

/-- Using a countable union is legitimate: positive summable radii force
the index set to be countable, even when it was not given as such. -/
lemma interval_cost {S : Set ℂ} {a b : ℝ} {ι : Type}
    (c : BoundedDiscCover S b ι) (h : ∀ x : ℝ, |x| ≤ 2*a → (x : ℂ) ∈ S) :
    2*a ≤ b := by
  have : Countable ι := countable_univ_iff.mp
    (c.h_summable.countable_support.mono (fun i _ => (c.h_pos i).ne'))
  let I := fun i => Icc ((c.C i).re - c.R i) ((c.C i).re + c.R i)
  have he : Icc (-(2*a)) (2*a) ⊆ ⋃ i, I i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (c.h_cover (h x (abs_le.mpr hx)))
    rw [mem_closedBall,dist_eq_norm] at hi
    have hh := (Complex.abs_re_le_norm ((x : ℂ) - c.C i)).trans hi
    rw [Complex.sub_re,Complex.ofReal_re,abs_le] at hh
    exact mem_iUnion.mpr ⟨i,by
      change _ ≤ x ∧ x ≤ _
      constructor <;> linarith⟩
  have hm : volume (Icc (-(2*a)) (2*a)) ≤ ∑' i, volume (I i) :=
    (measure_mono he).trans (measure_iUnion_le I)
  have hi (i : ι) : volume (I i) = ENNReal.ofReal (2*c.R i) := by
    unfold I
    rw [Real.volume_Icc]
    congr 1;ring
  simp only [hi,Real.volume_Icc] at hm
  have hn : ∀ i, 0 ≤ 2*c.R i := fun i => mul_nonneg (by norm_num) (c.h_pos i).le
  rw [←ENNReal.ofReal_tsum_of_nonneg hn (c.h_summable.mul_left 2),
    ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hn),tsum_mul_left] at hm
  linarith [c.h_bdd]

/-- Every smaller universal bound fails, even allowing an arbitrary
summable family of disks. No assertion of equality for a fixed degree. -/
theorem erdos_509_sharp : ∀ b : ℝ, b < 2 →
    ∃ f : ℂ[X], f.Monic ∧ f.natDegree ≠ 0 ∧
      ¬ ∃ ι : Type, Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} b ι) := by
  intro b hb
  obtain ⟨a,ha,ha'⟩ := exists_between (show max (b/2) 0 < 1 by rw [max_lt_iff];constructor <;> linarith)
  obtain ⟨ha₀,ha₁⟩ := max_lt_iff.mp ha
  have ht : Tendsto (fun k : ℕ => 2 * a^(2^k : ℕ)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ha₁.le ha').comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))).const_mul (2:ℝ)
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨f,hm,hn,h⟩ := dyadic a k
  refine ⟨f,hm,hn,?_⟩
  rintro ⟨ι,⟨c⟩⟩
  apply (show b < 2*a by linarith).not_ge
  refine interval_cost c ?_
  intro x hx
  obtain ⟨t,ht,hu⟩ := h x hx
  change ‖f.eval (x:ℂ)‖ ≤ 1
  rw [ht,Complex.norm_real,Real.norm_eq_abs]
  exact hu.trans hk.le

#check erdos_509_sharp
#print axioms erdos_509_sharp
end Erdos509
