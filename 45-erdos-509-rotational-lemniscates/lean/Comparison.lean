import Analysis
import Cover

open MeasureTheory Set Filter Topology Polynomial
noncomputable section
namespace Split509

/-- A difference of the two hinges used in (5) and (10). -/
def hinge (g G : ℝ → ℝ → ℝ) (x y u : ℝ) :=
  max (u - g x y) 0 - max (u - G x y) 0

/-- Analytic data sufficient for comparing one piece with an interval.
    The variables f and H here represent d'' and D'' respectively.
    Values at the finite exceptional set are immaterial for integrals.
    The field 'energy' combines the identity in (12) with the lower bound,
    before applying either the vertical estimate or cancellation. -/
structure Comparison (c a : ℝ) where
  positive : 0 < a
  g : ℝ → ℝ → ℝ
  G : ℝ → ℝ → ℝ
  d : ℝ → ℝ
  e : ℝ → ℝ
  f : ℝ → ℝ
  D : ℝ → ℝ
  E : ℝ → ℝ
  H : ℝ → ℝ
  bad : Finset ℝ
  κ : ℝ → Measure ℝ
  J : ℝ → ℝ
  cont : Continuous (fun x => d x*E x - e x*D x)
  left : Tendsto (fun x => d x*E x - e x*D x) atBot (𝓝 0)
  right : Tendsto (fun x => d x*E x - e x*D x) atTop (𝓝 0)
  derivs : ∀ x ∉ bad, HasDerivAt d (e x) x ∧ HasDerivAt e (f x) x ∧
                   HasDerivAt D (E x) x ∧ HasDerivAt E (H x) x
  costInt : Integrable (fun x => d x * H x)
  projectedInt : Integrable (fun x => D x * f x)
  remainderInt : Integrable J
  slices : ∀ᵐ x, IsFiniteMeasure (κ x) ∧ (κ x).real univ = H x ∧
    Integrable (Function.uncurry (hinge g G x)) (volume.prod (κ x)) ∧
    (∀ᵐ u ∂κ x, (∫ y, hinge g G x y u) ≤ d x) ∧
    J x = ∫ y, ∫ u, hinge g G x y u ∂κ x
  energy : 2*Real.pi * Real.log (c/a) ≤ (∫ x, J x) - (∫ x, D x*f x)

theorem Comparison.bound {c a : ℝ} (T : Comparison c a) : c ≤ a := by
  apply capacity_bound T.positive (by positivity : 0 < 2*Real.pi)
    T.remainderInt T.costInt _
    (cancellation T.d T.e T.f T.D T.E T.H T.bad T.cont T.left T.right
      T.costInt T.projectedInt T.derivs) T.energy
  filter_upwards [T.slices] with x hx
  obtain ⟨hfin, hm, hi, hb, hj⟩ := hx
  rw [hj, ← hm]
  exact vertical_bound _ _ _ hi hb

/-- This is an explicit *hypothesis* about every nonempty clopen piece.
    It calls for geometric separation and two sets of analytic data.
    It does not assume the inequality cap A + cap B ≤ cap S. -/
def Comparisons (f : ℂ[X]) : Prop :=
  ∀ S, Piece f S →
    (∃ z, S ⊆ Metric.closedBall z (2 * cap S)) ∨
    ∃ (A B : Set ℂ) (p : ℝ), A.Nonempty ∧ B.Nonempty ∧ IsCompact A ∧ IsCompact B ∧
      Disjoint A B ∧ S = A ∪ B ∧
      Nonempty (Comparison (cap A) (cap S * ((p+2)/4))) ∧
      Nonempty (Comparison (cap B) (cap S * ((2-p)/4)))

theorem split_of_comparisons {f : ℂ[X]} (h : Comparisons f) : Split f := by
  intro S hs
  rcases h S hs with disk | ⟨A,B,p,na,nb,ca,cb,hd,he,⟨L⟩,⟨R⟩⟩
  · exact Or.inl disk
  · refine Or.inr ⟨A,B,na,nb,ca,cb,hd,he,?_⟩
    linarith [L.bound,R.bound]

theorem finite_cover_of_comparisons (f : ℂ[X]) (hm : f.Monic) (hn : f.natDegree ≠ 0)
    (h : Comparisons f) : Cover (level f) 2 f.natDegree :=
  finite_cover_of_split f hm hn (split_of_comparisons h)

theorem erdos_509_of_comparisons
    (h : ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 → Comparisons f) :
    ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 →
      ∃ ι : Type, Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι) :=
  erdos_509_of_split (fun f hm hn => split_of_comparisons (h f hm hn))

#print axioms Comparison.bound
#print axioms split_of_comparisons
#print axioms finite_cover_of_comparisons
#print axioms erdos_509_of_comparisons
end Split509
