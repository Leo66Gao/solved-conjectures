import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- The disk-cover structure follows Google DeepMind's Formal Conjectures,
   FormalConjectures/ErdosProblems/509.lean, Apache-2.0, copyright 2025
   The Formal Conjectures Authors. Specialized to finite covers of ℂ. -/
open Polynomial Set Metric
noncomputable section
namespace Split509

def level (f : ℂ[X]) := {z : ℂ | ‖f.eval z‖ ≤ 1}

/-- The Chebyshev constant, using the infimum over all positive degrees. -/
def cap (S : Set ℂ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ q : ℂ[X], q.Monic ∧ q.natDegree ≠ 0 ∧
    ∀ z ∈ S, ‖q.eval z‖ ≤ r ^ q.natDegree}

theorem cap_level_le (f : ℂ[X]) (hm : f.Monic) (hn : f.natDegree ≠ 0) :
    cap (level f) ≤ 1 := by
  apply csInf_le
  · exact ⟨0, fun _ h => h.1⟩
  · exact ⟨zero_le_one, f, hm, hn, fun z hz => by rw [one_pow]; exact hz⟩

structure Piece (f : ℂ[X]) (S : Set ℂ) : Prop where
  ne : S.Nonempty
  sub : S ⊆ level f
  compact : IsCompact S
  rest : IsCompact (level f \ S)

variable {f : ℂ[X]} {S A B : Set ℂ}

theorem whole (hn : f.natDegree ≠ 0) : Piece f (level f) := by
  obtain ⟨z, hz⟩ := (f.isOpenQuotientMap_eval hn).surjective 0
  refine ⟨⟨z, by simp [level, hz]⟩, Subset.rfl, ?_, by simp⟩
  have hd := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)
  simpa [level, preimage, closedBall, dist_zero_right] using
    (f.isProperMap_eval hd).isCompact_preimage (isCompact_closedBall (0 : ℂ) 1)

/-- Every nonempty clopen piece maps onto the entire closed unit disk. -/
theorem onto_piece (hn : f.natDegree ≠ 0) (h : Piece f S) :
    closedBall (0 : ℂ) 1 ⊆ f.eval '' S := by
  let U := (level f \ S)ᶜ
  have ho : IsOpen (f.eval '' U) :=
    (f.isOpenQuotientMap_eval hn).isOpenMap _ h.rest.isClosed.isOpen_compl
  have hc : IsClosed (f.eval '' S) := (h.compact.image f.continuous).isClosed
  have hm : S ⊆ U := fun _ hz hbad => hbad.2 hz
  have hd : ∀ z : ℂ, f.eval z ∈ closedBall (0 : ℂ) 1 ↔ z ∈ level f :=
    fun z => by simp [level, mem_closedBall]
  intro y hy
  by_contra hbad
  obtain ⟨z,hz⟩ := h.ne
  have hu : closedBall (0 : ℂ) 1 ⊆ f.eval '' U ∪ (f.eval '' S)ᶜ := by
    intro w _
    by_cases hw : w ∈ f.eval '' S
    · exact Or.inl (image_mono hm hw)
    · exact Or.inr hw
  obtain ⟨w, hw, ⟨v,hv,rfl⟩, hv'⟩ :=
    (convex_closedBall (0 : ℂ) (1 : ℝ)).isPreconnected _ _ ho hc.isOpen_compl hu
      ⟨f.eval z, (hd z).2 (h.sub hz), z, hm hz, rfl⟩ ⟨y,hy,hbad⟩
  exact hv ⟨(hd v).1 hw, fun hh => hv' ⟨v,hh,rfl⟩⟩

theorem child (h : Piece f S) (ha : A.Nonempty) (ca : IsCompact A) (cb : IsCompact B)
    (hd : Disjoint A B) (he : S = A ∪ B) : Piece f A := by
  have hs : A ⊆ S := he.symm ▸ subset_union_left
  refine ⟨ha, hs.trans h.sub, ca, ?_⟩
  have hr : level f \ A = (level f \ S) ∪ B := by
    have := h.sub
    rw [Set.disjoint_left] at hd
    grind
  rw [hr]
  exact h.rest.union cb

/-- Precisely the analytic input used below. No line or connectedness data required. -/
def Split (f : ℂ[X]) : Prop :=
  ∀ S, Piece f S →
    (∃ z, S ⊆ closedBall z (2 * cap S)) ∨
    ∃ A B : Set ℂ, A.Nonempty ∧ B.Nonempty ∧ IsCompact A ∧ IsCompact B ∧
      Disjoint A B ∧ S = A ∪ B ∧ cap A + cap B ≤ cap S

open scoped Classical
def rootsIn (f : ℂ[X]) (S : Set ℂ) : Finset ℂ :=
  f.roots.toFinset.filter (· ∈ S)

theorem roots_pos (hm : f.Monic) (hn : f.natDegree ≠ 0) (h : Piece f S) :
    0 < (rootsIn f S).card := by
  obtain ⟨z,hz,he⟩ := onto_piece hn h (show (0 : ℂ) ∈ closedBall 0 1 by simp)
  apply Finset.card_pos.mpr
  exact ⟨z, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr he),hz⟩⟩

theorem roots_add (f : ℂ[X]) (hd : Disjoint A B) :
    (rootsIn f (A ∪ B)).card = (rootsIn f A).card + (rootsIn f B).card := by
  classical
  have he : rootsIn f (A ∪ B) = rootsIn f A ∪ rootsIn f B := by
    ext z
    simp [rootsIn, and_or_left]
  rw [he, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro z ha hb
  exact Set.disjoint_left.mp hd (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

def Cover (S : Set ℂ) (r : ℝ) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (C : ι → ℂ) (R : ι → ℝ),
    Fintype.card ι ≤ n ∧ (∀ i, 0 < R i) ∧ (∑ i, R i) ≤ r ∧
      ∀ z ∈ S, ∃ i, dist z (C i) ≤ R i

theorem join {m n : ℕ} {r s : ℝ} (ha : Cover A r m) (hb : Cover B s n) :
    Cover (A ∪ B) (r+s) (m+n) := by
  obtain ⟨ι,fi,c,u,hi,hu,hs,hc⟩ := ha
  obtain ⟨κ,fk,d,v,hk,hv,ht,hd⟩ := hb
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim c d, Sum.elim u v, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]; exact Nat.add_le_add hi hk
  · rintro (i|j)
    · exact hu i
    · exact hv j
  · rw [Fintype.sum_sum_type]; exact add_le_add hs ht
  · rintro z (h|h)
    · obtain ⟨i,hi'⟩ := hc z h
      exact ⟨.inl i,hi'⟩
    · obtain ⟨i,hi'⟩ := hd z h
      exact ⟨.inr i,hi'⟩

theorem disk_pos (hn : f.natDegree ≠ 0) (h : Piece f S) {c : ℂ} {r : ℝ}
    (hd : S ⊆ closedBall c r) : 0 < r := by
  obtain ⟨z,hz,h0⟩ := onto_piece hn h (show (0 : ℂ) ∈ closedBall 0 1 by simp)
  obtain ⟨w,hw,h1⟩ := onto_piece hn h (show (1 : ℂ) ∈ closedBall 0 1 by simp [mem_closedBall])
  have hne : z ≠ w := fun he => zero_ne_one (h0.symm.trans ((congrArg f.eval he).trans h1))
  have hzc := mem_closedBall.mp (hd hz)
  have hwc := mem_closedBall.mp (hd hw)
  linarith [dist_pos.mpr hne, dist_triangle_right z w c]

theorem cover_piece {S : Set ℂ} (hm : f.Monic) (hn : f.natDegree ≠ 0) (split : Split f)
    (h : Piece f S) : Cover S (2 * cap S) (rootsIn f S).card := by
  have hpos := roots_pos hm hn h
  rcases split S h with ⟨c,hc⟩ | ⟨A,B,ha,hb,ca,cb,hd,he,hcost⟩
  · exact ⟨Unit, inferInstance, fun _ => c, fun _ => 2 * cap S,
      by simpa using hpos, fun _ => disk_pos hn h hc, by simp,
      fun _ hz => ⟨(), mem_closedBall.mp (hc hz)⟩⟩
  · have hA := child h ha ca cb hd he
    have hB := child h hb cb ca hd.symm (he.trans (union_comm _ _))
    have hadd := congrArg (fun T => (rootsIn f T).card) he
    rw [roots_add f hd] at hadd
    have hpa := roots_pos hm hn hA
    have hpb := roots_pos hm hn hB
    obtain ⟨ι,fi,c,u,hi,hu,hs,hc⟩ :=
      join (cover_piece hm hn split hA) (cover_piece hm hn split hB)
    exact ⟨ι,fi,c,u,hi.trans hadd.ge,hu,by linarith,he.symm ▸ hc⟩
termination_by (rootsIn f S).card
decreasing_by all_goals (simp_all only [roots_add f hd]; omega)

theorem finite_cover_of_split (f : ℂ[X]) (hm : f.Monic) (hn : f.natDegree ≠ 0)
    (split : Split f) : Cover (level f) 2 f.natDegree := by
  obtain ⟨ι,fi,c,u,hi,hu,hs,hc⟩ := cover_piece hm hn split (whole hn)
  have hle : (rootsIn f (level f)).card ≤ f.natDegree :=
    (Finset.card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans f.card_roots')
  exact ⟨ι,fi,c,u,hi.trans hle,hu,by linarith [cap_level_le f hm hn],hc⟩

structure BoundedDiscCover (S : Set ℂ) (r : ℝ) (ι : Type) where
  C : ι → ℂ
  R : ι → ℝ
  h_cover : S ⊆ ⋃ i, closedBall (C i) (R i)
  h_summable : Summable R
  h_bdd : ∑' i, R i ≤ r
  h_pos : ∀ i, 0 < R i

theorem erdos_509_of_split (analysis : ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 → Split f) :
    ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 →
      ∃ ι : Type, Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι) := by
  intro f hm hn
  obtain ⟨ι,fi,c,u,_,hu,hs,hc⟩ := finite_cover_of_split f hm hn (analysis f hm hn)
  refine ⟨ι, ⟨⟨c,u,?_,(hasSum_fintype u).summable,by rwa [tsum_fintype],hu⟩⟩⟩
  intro z hz
  obtain ⟨i,hi⟩ := hc z hz
  exact mem_iUnion.mpr ⟨i, mem_closedBall.mpr hi⟩

#print axioms finite_cover_of_split
#print axioms erdos_509_of_split
end Split509
