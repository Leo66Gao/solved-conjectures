import ExactCapacity
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

open Polynomial Set Metric Topology Filter
noncomputable section
namespace Split509

variable {S A B : Set ℂ} {f q : ℂ[X]} {r : ℝ}

/-- Projection in the real Euclidean plane reduces the distance to every
    point of the original set, not just the distance to the set. -/
theorem project_root (hs : S.Nonempty) (u : ℂ) :
    ∃ v ∈ closedConvexHull ℝ S, ∀ z ∈ S, ‖z-v‖ ≤ ‖z-u‖ := by
  have hh : S ⊆ closedConvexHull ℝ S := subset_closedConvexHull
  have hc : Convex ℝ (closedConvexHull ℝ S) := convex_closedConvexHull
  obtain ⟨v,hv,he⟩ := exists_norm_eq_iInf_of_complete_convex (hs.mono hh)
    isClosed_closedConvexHull.isComplete hc u
  refine ⟨v,hv,?_⟩
  intro z hz
  have h := (norm_eq_iInf_iff_real_inner_le_zero hc hv).mp he z (hh hz)
  have heq := norm_sub_sq_real (u-v) (z-v)
  rw [sub_sub_sub_cancel_right,norm_sub_rev u z] at heq
  nlinarith [sq_nonneg ‖u-v‖,norm_nonneg (z-u),norm_nonneg (z-v)]

/-- Root projection retains the entire sublevel constraint on S. -/
theorem project_polynomial (hs : S.Nonempty) (hm : q.Monic) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = q.natDegree ∧
      (∀ w ∈ p.roots, w ∈ closedConvexHull ℝ S) ∧
      ∀ z ∈ S, ‖p.eval z‖ ≤ ‖q.eval z‖ := by
  choose v hv hd using project_root hs
  let m := q.roots.map v
  let p := (m.map (fun a => X - C a)).prod
  have hp : p.Monic := monic_multisetProd_X_sub_C m
  have he : p.roots = m := roots_multiset_prod_X_sub_C m
  refine ⟨p,hp,?_,?_,?_⟩
  · rw [(IsAlgClosed.splits p).natDegree_eq_card_roots,he,Multiset.card_map,
      (IsAlgClosed.splits q).natDegree_eq_card_roots]
  · rw [he]
    intro w hw
    obtain ⟨t,_,rfl⟩ := Multiset.mem_map.mp hw
    exact hv t
  · intro z hz
    rw [norm_eval_factors hp,norm_eval_factors hm,he,Multiset.map_map]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _)
      (fun x _ => hd x z hz)

def scales (S : Set ℂ) :=
  {s : ℝ | 0 ≤ s ∧ ∃ q : ℂ[X], q.Monic ∧ q.natDegree ≠ 0 ∧ S ⊆ body q s}

theorem scales_nonempty (hs : IsCompact S) : (scales S).Nonempty := by
  obtain ⟨r,h⟩ := isBounded_iff_subset_closedBall (0 : ℂ) |>.mp hs.isBounded
  refine ⟨max r 0,le_max_right _ _,X,monic_X,by simp,?_⟩
  intro z hz
  have hr : ‖z‖ ≤ r := by simpa [mem_closedBall] using h hz
  simpa [body] using hr.trans (le_max_left r 0)

theorem cap_mono (h : A ⊆ B) (hb : IsCompact B) : cap A ≤ cap B := by
  change sInf (scales A) ≤ sInf (scales B)
  apply le_csInf (scales_nonempty hb)
  rintro r ⟨hr,q,hm,hn,hq⟩
  exact csInf_le ⟨0,fun _ hu => hu.1⟩ ⟨hr,q,hm,hn,h.trans hq⟩

theorem cap_nonneg (hs : IsCompact S) : 0 ≤ cap S :=
  le_csInf (scales_nonempty hs) (fun _ h => h.1)

/-- For every larger scale one can require that all the roots of the
    enclosing lemniscate lie in the closed convex hull of S. -/
theorem enclosure (hs : S.Nonempty) (hk : IsCompact S) (hr : cap S < r) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree ≠ 0 ∧ S ⊆ body q r ∧
      ∀ w ∈ q.roots, w ∈ closedConvexHull ℝ S := by
  obtain ⟨s,⟨hs0,p,hp,hn,hps⟩,hsr⟩ := exists_lt_of_csInf_lt (scales_nonempty hk) hr
  obtain ⟨q,hq,hdeg,hw,hdom⟩ := project_polynomial hs hp
  refine ⟨q,hq,hdeg ▸ hn,?_,hw⟩
  intro z hz
  change ‖q.eval z‖ ≤ r^q.natDegree
  rw [hdeg]
  exact (hdom z hz).trans ((show ‖p.eval z‖ ≤ s^p.natDegree from hps hz).trans
    (pow_le_pow_left₀ hs0 hsr.le _))

/-- A nonempty compact side of a compact partition of a polynomial body
    contains a root. This works even at a critical value. -/
theorem side_root (hm : q.Monic) (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (ha : A.Nonempty) (ca : IsCompact A) (cb : IsCompact B)
    (hd : Disjoint A B) (he : body q r = A ∪ B) : ∃ w ∈ q.roots, w ∈ A := by
  have ho : IsOpen (q.eval '' Bᶜ) :=
    (q.isOpenQuotientMap_eval hn).isOpenMap _ cb.isClosed.isOpen_compl
  have hc : IsClosed (q.eval '' A) := (ca.image q.continuous).isClosed
  have hsub : A ⊆ Bᶜ := Set.disjoint_left.mp hd
  let D := closedBall (0 : ℂ) (r^q.natDegree)
  have hD (z : ℂ) : q.eval z ∈ D ↔ z ∈ body q r := by simp [D,body,mem_closedBall]
  suffices (0 : ℂ) ∈ q.eval '' A by
    obtain ⟨w,hw,hw0⟩ := this
    exact ⟨w,(mem_roots hm.ne_zero).mpr hw0,hw⟩
  by_contra h0
  have hu : D ⊆ q.eval '' Bᶜ ∪ (q.eval '' A)ᶜ := by
    intro w _
    by_cases hw : w ∈ q.eval '' A
    · exact Or.inl (image_mono hsub hw)
    · exact Or.inr hw
  obtain ⟨z,hz⟩ := ha
  have hz' : z ∈ body q r := he.symm ▸ (Or.inl hz : z ∈ A ∪ B)
  have h0' : (0 : ℂ) ∈ D := mem_closedBall_self (pow_pos hr _).le
  obtain ⟨_,hw,⟨v,hv,rfl⟩,hv'⟩ := (convex_closedBall (0 : ℂ) (r^q.natDegree)).isPreconnected
    _ _ ho hc.isOpen_compl hu ⟨_,(hD z).mpr hz',z,hsub hz,rfl⟩ ⟨0,h0',h0⟩
  exact hv (((he ▸ (hD v).mp hw : v ∈ A ∪ B)).resolve_left (fun h => hv' ⟨v,h,rfl⟩))

/-- Why the separating line for the enclosure genuinely cuts S. -/
theorem cut_nonempty (hs : S ⊆ A ∪ B) (sep : Disjoint (closedConvexHull ℝ A)
    (closedConvexHull ℝ B)) (hw : ∃ w ∈ A, w ∈ closedConvexHull ℝ S) :
    (S ∩ A).Nonempty := by
  obtain ⟨w,ha,hh⟩ := hw
  by_contra h
  have hsb : S ⊆ B := fun z hz => (hs hz).resolve_left (fun ha => h ⟨z,hz,ha⟩)
  have hh' : closedConvexHull ℝ S ⊆ closedConvexHull ℝ B :=
    closedConvexHull_min (hsb.trans subset_closedConvexHull)
      convex_closedConvexHull isClosed_closedConvexHull
  exact Set.disjoint_left.mp sep (subset_closedConvexHull ha) (hh' hh)

end Split509
