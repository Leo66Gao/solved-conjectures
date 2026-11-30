import FiberOrder
namespace Erdos338.FiberCore

private def words (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range (n+1)).flatMap (fun x => (words n k).map (List.cons x))

private theorem mem_words (n k : Nat) (xs : List Nat) :
    xs ∈ words n k ↔ xs.length=k ∧ ∀ x∈xs, x≤n := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [words]
  | succ k ih =>
    cases xs with
    | nil => simp [words,List.mem_flatMap,List.mem_map]
    | cons x l =>
      constructor
      · intro h
        obtain ⟨a,ha,w⟩ := List.mem_flatMap.mp h
        obtain ⟨v,hv,e⟩ := List.mem_map.mp w
        cases e
        obtain ⟨len,mem⟩ := (ih l).mp hv
        have := List.mem_range.mp ha
        exact ⟨by simp [len],List.forall_mem_cons.mpr ⟨by omega,mem⟩⟩
      · rintro ⟨len,mem⟩
        obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp mem
        refine List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (by omega),?_⟩
        exact List.mem_map.mpr ⟨l,(ih l).mpr ⟨by simpa using len,hl⟩,rfl⟩

private theorem entry_le_sum {a : Nat} {xs : List Nat} (h : a ∈ xs) : a≤xs.sum := by
  have := (List.perm_cons_erase h).sum_nat
  simp only [List.sum_cons] at this; omega

noncomputable def allFacets (A : Nat→Prop) (n k : Nat) : List (List Nat) := by
  classical exact (words n k).filter (fun xs => decide (Facet A n k xs))

theorem mem_allFacets (A : Nat→Prop) (n k : Nat) (xs : List Nat) :
    xs∈allFacets A n k ↔ Facet A n k xs := by
  classical
  simp only [allFacets,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
  intro H
  obtain ⟨_,len,_,c,_,sm⟩ := H
  exact (mem_words n k xs).mpr ⟨len,fun a ha => Nat.le_trans (entry_le_sum ha) (by omega)⟩

private def supportedBy (C : List (List Nat)) (xs : List Nat) : Prop :=
  ∀ c∈xs, ∃ ys ∈ C, ∃ x, x∉xs ∧ ys.Perm (x::xs.erase c)

private noncomputable def step (C : List (List Nat)) : List (List Nat) := by
  classical exact C.filter (fun xs => decide (supportedBy C xs))

private theorem mem_step (C : List (List Nat)) (xs : List Nat) :
    xs∈step C ↔ xs∈C ∧ supportedBy C xs := by classical simp [step]

private theorem step_lt {C : List (List Nat)} (hn : ¬NoFreeRidge C) :
    (step C).length<C.length := by
  classical
  have le : (step C).length≤C.length := List.length_filter_le _ C
  apply Nat.lt_of_le_of_ne le
  intro eq; apply hn
  intro xs hx
  have h := List.length_filter_eq_length_iff.mp eq xs hx
  change supportedBy C xs
  simpa only [decide_eq_true_eq] using h

noncomputable def peel (C : List (List Nat)) : Nat → List (List Nat)
  | 0 => C
  | j+1 => peel (step C) j

private theorem step_eq {C : List (List Nat)} (hs : NoFreeRidge C) : step C = C := by
  classical
  apply List.filter_eq_self.mpr
  exact fun a ha => decide_eq_true (hs _ ha)

private theorem stable_peel {C : List (List Nat)} (hs : NoFreeRidge C) (k : Nat) : peel C k=C := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [peel,step_eq hs] using ih

private theorem peel_stable (k : Nat) (C : List (List Nat)) (len : C.length≤k) :
    NoFreeRidge (peel C k) := by
  induction k generalizing C with
  | zero =>
    have : C=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst C; simp [peel,NoFreeRidge]
  | succ k ih =>
    by_cases hs : NoFreeRidge C
    · rwa [stable_peel hs]
    · have := step_lt hs
      exact ih (step C) (by omega)

private theorem peel_sub (k : Nat) (C : List (List Nat)) :
    ∀ xs ∈ peel C k, xs∈C := by
  induction k generalizing C with
  | zero => exact fun _ h => h
  | succ k ih => exact fun xs hx => ((mem_step C xs).mp (ih (step C) _ hx)).1

private theorem keptFamily (Q : List (List Nat)) (hq : NoFreeRidge Q) (k : Nat)
    (C : List (List Nat)) (sub : ∀ xs∈Q, xs∈C) : ∀ xs∈Q, xs∈peel C k := by
  induction k generalizing C with
  | zero => exact sub
  | succ k ih =>
    apply ih (step C)
    intro xs hx
    apply (mem_step C xs).mpr
    refine ⟨sub _ hx,fun c hc => ?_⟩
    obtain ⟨ys,hy,x,ht,hp⟩ := hq xs hx c hc
    exact ⟨ys,sub ys hy,x,ht,hp⟩

/-- A fixed finite operator from A and a target alone; no chosen witness family. -/
noncomputable def finalCore (A : Nat→Prop) (n k : Nat) : List (List Nat) :=
  let F := allFacets A n k
  peel F F.length

theorem hasCore_iff_pruning_nonempty (A : Nat→Prop) (n k : Nat) :
    HasCore A n k ↔ finalCore A n k ≠ [] := by
  let F := allFacets A n k
  constructor
  · rintro ⟨Q,nonempty,fac,hs⟩ h
    apply nonempty
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro xs hx
    have mem := keptFamily Q hs F.length F (fun x hx => (mem_allFacets A n k x).mpr (fac x hx)) xs hx
    change xs ∈ finalCore A n k at mem
    rw [h] at mem; exact List.not_mem_nil mem
  · intro h
    refine ⟨finalCore A n k,h,?_,peel_stable F.length F (by omega)⟩
    intro xs hx
    exact (mem_allFacets A n k xs).mp (peel_sub F.length F xs hx)

theorem equal_order_iff_final_core {A : Nat→Prop} {h : Nat}
    (ord : LeastAt (Growth.Mixed.OrdinaryAtMost A) h) :
    LeastAt (Growth.RestrictedAtMost A) h ↔
      ∃ N, ∀ n≥N, ∃ k, k+1≤h ∧ finalCore A n k ≠ [] := by
  rw [equal_order_iff_ridge_core ord]
  unfold CoreCoverage
  simp only [hasCore_iff_pruning_nonempty]

#print axioms hasCore_iff_pruning_nonempty
#print axioms equal_order_iff_final_core
end Erdos338.FiberCore
