import FiberPeeling
import StructuralTrace

namespace Erdos338.FiberCore
open CatalogueAdapter

/-- The exact extended-natural-valued order statement in the published project.
The first two equivalences only reuse its existing bridge between an exact
least rank and coverage at that rank. The combinatorial step is FiberCore. -/
theorem catalogue_equal_orders_iff_ridge_core {A : Set ℕ} {h : ℕ}
    (ord : basisOrder A = (h : ℕ∞)) :
    restrictedOrder A = basisOrder A ↔ CoreCoverage A h :=
  (SparseTrace.equal_orders_iff_sparse_trace ord).trans
    ((SparseTrace.restricted_iff_sparse_trace A h).symm.trans
      (restricted_iff_list.trans (restrictedAtMost_iff_coreCoverage A h)))
/-- The original order symbols with the unique terminal output of full peeling. -/
theorem catalogue_equal_orders_iff_final_core {A : Set ℕ} {h : ℕ}
    (ord : basisOrder A = (h : ℕ∞)) :
    restrictedOrder A = basisOrder A ↔
      ∃ N, ∀ n≥N, ∃ k, k+1≤h ∧ finalCore A n k ≠ [] := by
  rw [catalogue_equal_orders_iff_ridge_core ord]
  constructor
  · rintro ⟨N,H⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨k,b,c⟩ := H n hn
    exact ⟨k,b,(hasCore_iff_pruning_nonempty (fun m => m∈A) n k).mp c⟩
  · rintro ⟨N,H⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨k,b,c⟩ := H n hn
    exact ⟨k,b,(hasCore_iff_pruning_nonempty (fun m => m∈A) n k).mpr c⟩

end Erdos338.FiberCore
