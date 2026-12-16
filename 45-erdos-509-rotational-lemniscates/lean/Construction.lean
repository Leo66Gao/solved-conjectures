import Energy

open Set Filter Topology MeasureTheory Polynomial
noncomputable section
namespace Split509

def wronskian (g : Field2) (p x : ℝ) :=
  deficit g p x * deriv (D p) x - deriv (deficit g p) x * D p x

/-- Remaining one-dimensional derivative and integrability obligations.
    All functions are fixed by g and p, including both derivative traces. -/
structure Regularity (g : Field2) (p : ℝ) : Prop where
  cont : Continuous (wronskian g p)
  left : Tendsto (wronskian g p) atBot (𝓝 0)
  right : Tendsto (wronskian g p) atTop (𝓝 0)
  smooth : ∃ bad : Finset ℝ, ∀ x ∉ bad,
    DifferentiableAt ℝ (deficit g p) x ∧ DifferentiableAt ℝ (deriv (deficit g p)) x ∧
    DifferentiableAt ℝ (D p) x ∧ DifferentiableAt ℝ (deriv (D p)) x
  costInt : Integrable (fun x => deficit g p x * density (D p) x)
  projectedInt : Integrable (projected g p)
  areaInt : Integrable (residual g p) plane
  slice : ∀ᵐ x, RegularSlice (remainder p x) (b x) ∧
    -plusSlope (remainder p x) 0 = density (D p) x

variable {q : ℂ[X]} {r p c : ℝ}

theorem slice_formula (hn : q.natDegree ≠ 0) (hr : 0 < r) (x y : ℝ)
    (hs : RegularSlice (remainder p x) (b x)) :
    residual (profile q r) p (x,y) =
      ∫ u, hinge (profile q r) G x y u ∂curvature (remainder p x) (b x) := by
  obtain ⟨hg,eg⟩ := hs.representation (prof_nn hn hr x y)
  obtain ⟨hG,eG⟩ := hs.representation (G_nonneg x y)
  unfold hinge
  rw [integral_sub hg hG,eg,eG]
  rfl

/-- No abstract comparison witness is supplied to this constructor. -/
def fromGreen (hn : q.natDegree ≠ 0) (hr : 0 < r) (hp : -2 < p) (hc : 0 < c)
    (hs : StarInput (profile q r) p) (ht : Regularity (profile q r) p)
    (he : Planar (profile q r) p r c) : Comparison c (r * ratio p) where
  positive := mul_pos hr (by unfold ratio; linarith)
  g := profile q r
  G := G
  d := deficit (profile q r) p
  e := deriv (deficit (profile q r) p)
  f := density (deficit (profile q r) p)
  D := D p
  E := deriv (D p)
  H := density (D p)
  bad := ht.smooth.choose
  κ := fun x => curvature (remainder p x) (b x)
  J := fun x => ∫ y, residual (profile q r) p (x,y)
  cont := ht.cont
  left := ht.left
  right := ht.right
  derivs := by
    intro x hx
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ht.smooth.choose_spec x hx
    exact ⟨h₁.hasDerivAt,h₂.hasDerivAt,h₃.hasDerivAt,h₄.hasDerivAt⟩
  costInt := ht.costInt
  projectedInt := ht.projectedInt
  remainderInt := ht.areaInt.integral_prod_left
  slices := by
    filter_upwards [ht.slice] with x hx
    obtain ⟨h,h₀⟩ := hx
    have hf := h.finite
    refine ⟨hf,h.mass.trans h₀,hinge_prod hr hs x,
      Eventually.of_forall (hinge_bound hn hr hs x),?_⟩
    exact integral_congr_ae (Eventually.of_forall fun y => slice_formula hn hr x y h)
  energy := he.lower hr hc (by unfold ratio; linarith) ht.areaInt

theorem side_bound (hn : q.natDegree ≠ 0) (hr : 0 < r) (hp : -2 < p)
    (hs : StarInput (profile q r) p) (ht : Regularity (profile q r) p)
    (he : 0 < c → Planar (profile q r) p r c) : c ≤ r * ratio p := by
  rcases le_or_gt c 0 with h | h
  · exact h.trans (mul_pos hr (show 0 < ratio p by unfold ratio; linarith)).le
  exact (fromGreen hn hr hp h hs ht (he h)).bound

end Split509
