import Construction
import Transfer

open Polynomial Set Metric
noncomputable section
namespace Split509

/-- Precompose q with z ↦ w*z + o, leaving the level r^n unchanged. -/
def pulled (q : ℂ[X]) (o w : ℂ) := q.comp (C w * X + C o)
def coord (o w z : ℂ) := ((z-o)/w).re
def side (q : ℂ[X]) (r : ℝ) (o w : ℂ) (p : ℝ) :=
  body q r ∩ {z | coord o w z ≤ p}

variable {q : ℂ[X]} {r p : ℝ} {o w z : ℂ}

lemma pulled_degree (hw : w ≠ 0) : (pulled q o w).natDegree = q.natDegree := by
  simp [pulled,natDegree_comp,natDegree_add_C,natDegree_C_mul hw]

lemma pulled_body (hw : w ≠ 0) :
    (z-o)/w ∈ body (pulled q o w) r ↔ z ∈ body q r := by
  have he : w*((z-o)/w) + o = z := by field_simp; ring
  simp only [body, mem_ofPred_eq,pulled_degree hw]
  simp [pulled,eval_comp,he]

lemma coord_cont (o w : ℂ) : Continuous (coord o w) := by
  unfold coord
  fun_prop

lemma coord_neg (o w z : ℂ) : coord o (-w) z = -coord o w z := by
  simp [coord,div_neg]

lemma side_compact (hn : q.natDegree ≠ 0) (r : ℝ) (o w : ℂ) (p : ℝ) :
    IsCompact (side q r o w p) :=
  (body_compact hn r).inter_right (isClosed_le (coord_cont o w) continuous_const)

lemma union_sides (q : ℂ[X]) (r : ℝ) (o w : ℂ) (p : ℝ) :
    body q r = side q r o w p ∪ side q r o (-w) (-p) := by
  ext u
  simp only [side,mem_union,mem_inter_iff,mem_ofPred_eq,coord_neg,neg_le_neg_iff,
    ← and_or_left,le_total,and_true]

lemma hull_strict {S : Set ℂ} (hc : IsCompact S) (hne : S.Nonempty)
    (h : ∀ u ∈ S, coord o w u < p) :
    ∀ z ∈ closedConvexHull ℝ S, coord o w z < p := by
  obtain ⟨u,hu,hm⟩ := hc.exists_isMaxOn hne (coord_cont o w).continuousOn
  let L : ℂ →ₗ[ℝ] ℝ := Complex.reLm.comp (LinearMap.mulRight ℝ w⁻¹)
  have he : {v | coord o w v ≤ coord o w u} = {v | L v ≤ L u} := by
    ext v
    simp [coord,div_eq_mul_inv,sub_mul,L]
  have hv : Convex ℝ {v | coord o w v ≤ coord o w u} := by
    rw [he]; exact convex_halfSpace_le L.isLinear _
  have hs : S ⊆ {v | coord o w v ≤ coord o w u} := fun _ h' => hm h'
  intro v hv'
  exact lt_of_le_of_lt (closedConvexHull_min hs hv
    (isClosed_le (coord_cont o w) continuous_const) hv' : coord o w v ≤ coord o w u) (h u hu)

lemma strict_cut (hn : q.natDegree ≠ 0) (hr : 0 < r) (hw : w ≠ 0)
    (hs : StarInput (profile (pulled q o w) r) p) (hz : z ∈ body q r) :
    coord o w z ≠ p := by
  intro he
  have he' : xy p ((z-o)/w).im = (z-o)/w := by
    apply Complex.ext
    · rw [xy_re]; exact he.symm
    · rw [xy_im]
  have hd : (pulled q o w).natDegree ≠ 0 := by rwa [pulled_degree hw]
  apply gap hd hr hs ((z-o)/w).im
  rw [he',pulled_body hw]
  exact hz

structure SideAnalysis (q : ℂ[X]) (r : ℝ) (o w : ℂ) (p : ℝ) : Prop where
  star : StarInput (profile (pulled q o w) r) p
  regular : Regularity (profile (pulled q o w) r) p
  planar : 0 < cap (side q r o w p) →
    Planar (profile (pulled q o w) r) p r (cap (side q r o w p))

/-- The outstanding analytic theorem only concerns whole polynomial
    lemniscates. No capacity split or abstract Comparison is an input. -/
def PolynomialAnalysis : Prop :=
  ∀ (q : ℂ[X]) (r : ℝ), q.Monic → q.natDegree ≠ 0 → 0 < r →
    (∃ c, body q r ⊆ closedBall c (2*r)) ∨
    ∃ (o w : ℂ) (p : ℝ), ‖w‖ = r ∧ -2 < p ∧ p < 2 ∧
      SideAnalysis q r o w p ∧ SideAnalysis q r o (-w) (-p)

theorem split_of_analysis (H : PolynomialAnalysis) : BodySplit := by
  intro q r hm hn hr
  rcases H q r hm hn hr with hd | ⟨o,w,p,hw,hp,hp',hl,hh⟩
  · exact Or.inl hd
  right
  have hw' : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hr : 0 < ‖w‖)
  have hd : (pulled q o w).natDegree ≠ 0 := by rwa [pulled_degree hw']
  have hd' : (pulled q o (-w)).natDegree ≠ 0 := by rwa [pulled_degree (neg_ne_zero.mpr hw')]
  have hL := side_bound hd hr hp hl.star hl.regular hl.planar
  have hR := side_bound hd' hr (by linarith : -2 < -p) hh.star hh.regular hh.planar
  unfold ratio at hL hR
  have hu := union_sides q r o w p
  have hc := cap_body hm hn hr
  have na : (side q r o w p).Nonempty := by
    by_contra! h
    rw [h,empty_union] at hu
    rw [← hu,hc] at hR
    nlinarith
  have nb : (side q r o (-w) (-p)).Nonempty := by
    by_contra! h
    rw [h,union_empty] at hu
    rw [← hu,hc] at hL
    nlinarith
  have ca := side_compact hn r o w p
  have cb := side_compact hn r o (-w) (-p)
  have sep : Disjoint (closedConvexHull ℝ (side q r o w p))
      (closedConvexHull ℝ (side q r o (-w) (-p))) := by
    have hgap := fun z hz => strict_cut (z := z) hn hr hw' hl.star hz
    refine disjoint_left.mpr fun z ha hb => ?_
    have h₁ := hull_strict ca na (o := o) (w := w) (p := p)
      (fun u h => lt_of_le_of_ne h.2 (hgap u h.1)) z ha
    have h₂ := hull_strict cb nb (o := o) (w := -w) (p := -p)
      (fun u h => lt_of_le_of_ne h.2 (by rw [coord_neg,ne_eq,neg_inj]; exact hgap u h.1)) z hb
    rw [coord_neg] at h₂
    linarith
  refine ⟨⟨_,_⟩,⟨na,nb,ca,cb,sep.mono subset_closedConvexHull
    subset_closedConvexHull,hu⟩,sep,?_⟩
  change cap (side q r o w p) + cap (side q r o (-w) (-p)) ≤ r
  linarith

theorem finite_cover_of_analysis (H : PolynomialAnalysis) (q : ℂ[X])
    (hm : q.Monic) (hn : q.natDegree ≠ 0) : Cover (level q) 2 q.natDegree :=
  finite_cover_of_split q hm hn (transfer (split_of_analysis H) hm hn)

theorem erdos_509_of_analysis (H : PolynomialAnalysis) :
    ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 →
      ∃ ι : Type, Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι) :=
  erdos_509_of_body_split (split_of_analysis H)

end Split509
