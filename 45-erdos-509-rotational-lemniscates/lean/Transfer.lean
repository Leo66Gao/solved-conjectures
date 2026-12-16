import Enclosure

open Polynomial Set Metric Topology Filter
noncomputable section
namespace Split509
variable {f : ℂ[X]} {A B S : Set ℂ}

lemma piece_sdiff (ha : Piece f A) (hb : Piece f B) (hne : (A \ B).Nonempty) :
    Piece f (A \ B) := by
  have he : A \ B = A ∩ (level f \ B) := by
    have := ha.sub
    grind
  have he' : level f \ (A \ B) = (level f \ A) ∪ B := by
    have := hb.sub
    grind
  exact ⟨hne,sdiff_subset.trans ha.sub,he.symm ▸ ha.compact.inter hb.rest,
    he'.symm ▸ ha.rest.union hb.compact⟩

def marked (f : ℂ[X]) (A : Set ℂ) := A ∩ {z | f.eval z = 0}

theorem piece_sub_of_marked_sub (hn : f.natDegree ≠ 0) (ha : Piece f A) (hb : Piece f B)
    (h : marked f A ⊆ marked f B) : A ⊆ B := by
  intro z hz
  by_contra hbz
  have hd := piece_sdiff ha hb ⟨z,hz,hbz⟩
  obtain ⟨w,⟨hw,hwb⟩,he⟩ := onto_piece hn hd (show (0 : ℂ) ∈ closedBall 0 1 by simp)
  exact hwb (h ⟨hw,he⟩).1

/-- Only finitely many compact partitions can occur. No limit of separating
    lines, which could meet the conductor, is required. -/
theorem finite_pieces (hm : f.Monic) (hn : f.natDegree ≠ 0) :
    {A | Piece f A}.Finite := by
  have hf : {z | f.eval z = 0}.Finite := finite_setOfPred_isRoot hm.ne_zero
  apply Set.Finite.of_injOn (f := marked f) _ _ hf.powerset
  · intro A _
    exact inter_subset_right
  · intro A ha B hb h
    exact Subset.antisymm (piece_sub_of_marked_sub hn ha hb h.le)
      (piece_sub_of_marked_sub hn hb ha h.ge)

def parts (S : Set ℂ) : Set (Set ℂ × Set ℂ) :=
  {u | u.1.Nonempty ∧ u.2.Nonempty ∧ IsCompact u.1 ∧ IsCompact u.2 ∧
    Disjoint u.1 u.2 ∧ S = u.1 ∪ u.2}

lemma parts_finite (hm : f.Monic) (hn : f.natDegree ≠ 0) (hs : Piece f S) :
    (parts S).Finite := by
  apply ((finite_pieces hm hn).prod (finite_pieces hm hn)).subset
  rintro ⟨A,B⟩ ⟨ha,hb,ca,cb,hd,he⟩
  exact ⟨child hs ha ca cb hd he,child hs hb cb ca hd.symm (he.trans (union_comm _ _))⟩

def alternative (S : Set ℂ) (r : ℝ) : Prop :=
  (∃ z, S ⊆ closedBall z (2*r)) ∨ ∃ u ∈ parts S, cap u.1 + cap u.2 ≤ r

/-- Closedness of the disk alternative on a bounded interval of budgets. -/
lemma disk_budgets_closed (hs : S.Nonempty) (a : ℝ) :
    IsClosed {r | r ∈ Icc a (a+1) ∧ ∃ c, S ⊆ closedBall c (2*r)} := by
  obtain ⟨w,hw⟩ := hs
  let T := Icc a (a+1) ×ˢ closedBall w (2*(a+1))
  let C := ⋂ z ∈ S, {v : ℝ × ℂ | dist z v.2 ≤ 2*v.1}
  have ht : IsCompact T := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc : IsClosed C := isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (by fun_prop)
  have he : {r | r ∈ Icc a (a+1) ∧ ∃ c, S ⊆ closedBall c (2*r)} = Prod.fst '' (T ∩ C) := by
    ext r
    constructor
    · rintro ⟨hr,c,hd⟩
      have hw' := mem_closedBall.mp (hd hw)
      have hd' : c ∈ closedBall w (2*(a+1)) := by
        rw [mem_closedBall,dist_comm]
        linarith [hr.2]
      exact ⟨⟨r,c⟩,⟨⟨hr,hd'⟩,mem_iInter₂.mpr fun z hz => mem_closedBall.mp (hd hz)⟩,rfl⟩
    · rintro ⟨⟨r,c⟩,⟨⟨hr,_⟩,hc'⟩,rfl⟩
      exact ⟨hr,c,fun z hz => mem_closedBall.mpr (mem_iInter₂.mp hc' z hz)⟩
  rw [he]
  exact ((ht.inter_right hc).image continuous_fst).isClosed

lemma alternative_limit (hm : f.Monic) (hn : f.natDegree ≠ 0) (hs : Piece f S)
    (h : ∀ r > cap S, alternative S r) : alternative S (cap S) := by
  let a := cap S
  let D := {r | r ∈ Icc a (a+1) ∧ ∃ c, S ⊆ closedBall c (2*r)}
  let P := ⋃ u ∈ parts S, Ici (cap u.1 + cap u.2)
  have hc : IsClosed (D ∪ P) := (disk_budgets_closed hs.ne a).union
    ((parts_finite hm hn hs).isClosed_biUnion (fun _ _ => isClosed_Ici))
  have ha : a ∈ D ∪ P := by
    apply hc.mem_of_tendsto (show Tendsto id (𝓝[>] a) (𝓝 a) from nhdsWithin_le_nhds)
    filter_upwards [Ioc_mem_nhdsGT (show a < a+1 by linarith)] with r hr
    rcases h r hr.1 with hd | ⟨u,hu,hle⟩
    · exact Or.inl ⟨⟨hr.1.le,hr.2⟩,hd⟩
    · exact Or.inr (mem_iUnion₂.mpr ⟨u,hu,hle⟩)
  rcases ha with hd|hp
  · exact Or.inl hd.2
  · obtain ⟨u,hu,hle⟩ := mem_iUnion₂.mp hp
    exact Or.inr ⟨u,hu,hle⟩

/-- This condition involves *whole* polynomial lemniscates only. -/
def BodySplit : Prop :=
  ∀ (q : ℂ[X]) (r : ℝ), q.Monic → q.natDegree ≠ 0 → 0 < r →
    (∃ c, body q r ⊆ closedBall c (2*r)) ∨
    ∃ u ∈ parts (body q r), Disjoint (closedConvexHull ℝ u.1) (closedConvexHull ℝ u.2) ∧
      cap u.1 + cap u.2 ≤ r

theorem transfer (H : BodySplit) (hm : f.Monic) (hn : f.natDegree ≠ 0) : Split f := by
  intro S hs
  have ht : alternative S (cap S) := by
    apply alternative_limit hm hn hs
    intro r hr
    have hr' := (cap_nonneg hs.compact).trans_lt hr
    obtain ⟨q,hq,hdeg,hsq,hroots⟩ := enclosure hs.ne hs.compact hr
    rcases H q r hq hdeg hr' with ⟨c,hc⟩ | ⟨⟨A,B⟩,⟨ha,hb,ca,cb,hd,he⟩,sep,hcost⟩
    · exact Or.inl ⟨c,hsq.trans hc⟩
    right
    change body q r = A ∪ B at he
    have hsub : S ⊆ A ∪ B := hsq.trans he.le
    obtain ⟨u,hu,hu'⟩ := side_root hq hdeg hr' ha ca cb hd he
    obtain ⟨v,hv,hv'⟩ := side_root hq hdeg hr' hb cb ca hd.symm (he.trans (union_comm _ _))
    have na := cut_nonempty hsub sep ⟨u,hu',hroots u hu⟩
    have nb := cut_nonempty (hsub.trans (union_comm _ _).le) sep.symm ⟨v,hv',hroots v hv⟩
    refine ⟨⟨S ∩ A,S ∩ B⟩,⟨na,nb,hs.compact.inter ca,hs.compact.inter cb,
      hd.mono inter_subset_right inter_subset_right,?_⟩,?_⟩
    · exact (inter_eq_self_of_subset_left hsub).symm.trans (inter_union_distrib_left _ _ _)
    · exact (add_le_add (cap_mono inter_subset_right ca) (cap_mono inter_subset_right cb)).trans hcost
  rcases ht with h | ⟨⟨A,B⟩,⟨ha,hb,ca,cb,hd,he⟩,hle⟩
  · exact Or.inl h
  · exact Or.inr ⟨A,B,ha,hb,ca,cb,hd,he,hle⟩

theorem erdos_509_of_body_split (H : BodySplit) :
    ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 →
      ∃ ι : Type, Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι) :=
  erdos_509_of_split fun _ hm hn => transfer H hm hn

end Split509
