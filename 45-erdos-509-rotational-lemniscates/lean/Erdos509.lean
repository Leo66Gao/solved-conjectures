import WeakConclusion
import DiskAssembly

/- The structure and final statement below are adapted from
   FormalConjectures/ErdosProblems/509.lean, © 2025 The Formal Conjectures
   Authors, Apache-2.0. See LICENSE-FormalConjectures. The proof does not
   import or assume the Formal Conjectures theorem. -/

open Polynomial
noncomputable section

namespace Split509

/-- The integrated comparison for the actual polynomial and reference graphs. -/
theorem energyComparison_verified : EnergyComparison := by
  intro q r p hb hp hp' hs
  exact ⟨hb.energy_diff_int hp hp' hs, hb.energy_nonpos hp hp' hs⟩

/-- The analytic split used by the transfer and disk induction. -/
theorem bodySplit_verified : BodySplit :=
  split_of_energy energyComparison_verified

/-- A stronger conclusion: at most the degree many closed disks, positive
radii, and no loss in the radius budget. -/
theorem erdos_509_finite (f : ℂ[X]) (hm : f.Monic) (hn : f.natDegree ≠ 0) :
    Cover (level f) 2 f.natDegree :=
  finite_cover_of_energy energyComparison_verified f hm hn

theorem erdos_509 :
    ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 →
      ∃ ι : Type, Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι) :=
  erdos_509_of_energy energyComparison_verified

end Split509

namespace Erdos509

universe u v
variable {M : Type u} [MetricSpace M]

/-- The generic metric-space cover in the Formal Conjectures statement. -/
structure BoundedDiscCover (S : Set M) (r : ℝ) (ι : Type v) where
  C : ι → M
  R : ι → ℝ
  h_cover : S ⊆ ⋃ (i : ι), Metric.closedBall (C i) (R i)
  h_summable : Summable (fun i : ι => R i)
  h_bdd : ∑' i, R i ≤ r
  h_pos : ∀ i, 0 < R i

/-- Field-by-field, checked conversion to the generic cover. -/
def ofComplexCover {S : Set ℂ} {r : ℝ} {ι : Type}
    (c : Split509.BoundedDiscCover S r ι) : BoundedDiscCover S r ι :=
  ⟨c.C, c.R, c.h_cover, c.h_summable, c.h_bdd, c.h_pos⟩

/-- Erdős Problem 509, in the formulation of Formal Conjectures. -/
theorem erdos_509 : ∀ (f : ℂ[X]), f.Monic → f.natDegree ≠ 0 →
    ∃ (ι : Type), Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι) := by
  intro f hm hn
  obtain ⟨ι, ⟨c⟩⟩ := Split509.erdos_509 f hm hn
  exact ⟨ι, ⟨ofComplexCover c⟩⟩

end Erdos509

#check Split509.energyComparison_verified
#check Split509.bodySplit_verified
#check Split509.erdos_509_finite
#check Split509.erdos_509
#check Erdos509.erdos_509
#print Split509.Cover
#print Erdos509.BoundedDiscCover
#print axioms Split509.energyComparison_verified
#print axioms Split509.bodySplit_verified
#print axioms Split509.erdos_509_finite
#print axioms Split509.erdos_509
#print axioms Erdos509.ofComplexCover
#print axioms Erdos509.erdos_509
