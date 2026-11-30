import FiberCore
import Erdos338.Growth

/-! This bridge imports (not copies) the published project's two at-most
predicates and packages their minimality at h. -/
namespace Erdos338.FiberCore

def CoreCoverage (A : Nat → Prop) (h : Nat) : Prop :=
  ∃ N, ∀ n≥N, ∃ k, k+1≤h ∧ HasCore A n k

theorem restrictedAtMost_iff_coreCoverage (A : Nat → Prop) (h : Nat) :
    Growth.RestrictedAtMost A h ↔ CoreCoverage A h := by
  constructor
  · rintro ⟨N,H⟩
    refine ⟨N+1,fun n hn => ?_⟩
    obtain ⟨xs,nd,adm,sm,len⟩ := H n (by omega)
    cases xs with
    | nil => simp at sm; omega
    | cons a xs =>
      refine ⟨xs.length,by simpa using len,(good_iff_ridgeCore A n xs.length).mp ?_⟩
      exact ⟨a::xs,nd,rfl,adm,sm⟩
  · rintro ⟨N,H⟩
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨k,hk,core⟩ := H n hn
    obtain ⟨xs,nd,sz,mem,sm⟩ := (good_iff_ridgeCore A n k).mpr core
    exact ⟨xs,nd,mem,sm,by omega⟩

def LeastAt (P : Nat → Prop) (h : Nat) : Prop :=
  P h ∧ ∀ k, P k → h≤k

/-- Exactly the original finite ordinary-order hypothesis; no hypothesis on
density, periodicity, asymptotic geometry or the restricted order. -/
theorem equal_order_iff_ridge_core {A : Nat → Prop} {h : Nat}
    (ord : LeastAt (Growth.Mixed.OrdinaryAtMost A) h) :
    LeastAt (Growth.RestrictedAtMost A) h ↔ CoreCoverage A h := by
  constructor
  · intro H; exact (restrictedAtMost_iff_coreCoverage A h).mp H.1
  · intro H
    refine ⟨(restrictedAtMost_iff_coreCoverage A h).mpr H,?_⟩
    rintro k ⟨N,hN⟩
    apply ord.2 k
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨xs,_,mem,sm,len⟩ := hN n hn
    exact ⟨xs,mem,sm,len⟩

#print axioms restrictedAtMost_iff_coreCoverage
#print axioms equal_order_iff_ridge_core
end Erdos338.FiberCore
