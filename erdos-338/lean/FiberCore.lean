import Std

/-! Pure ridge cores of one-step ordinary extension complexes. The families
are finite lists and facets are lists up to permutation, so no Mathlib is
needed. No distinctness condition is imposed on the ordinary completion. -/
namespace Erdos338.FiberCore

def Good (A : Nat → Prop) (n k : Nat) : Prop :=
  ∃ xs : List Nat, xs.Nodup ∧ xs.length=k ∧ (∀ x∈xs, A x) ∧ xs.sum=n

def Facet (A : Nat → Prop) (n k : Nat) (xs : List Nat) : Prop :=
  xs.Nodup ∧ xs.length=k ∧ (∀ x∈xs, A x) ∧ ∃ c, A c ∧ xs.sum+c=n

/-- Each ridge has a genuinely different cofacet: not a permutation or a
duplicate occurrence of the same facet. Facet vertex labels play no role in
the core condition beyond incidence. -/
def NoFreeRidge (C : List (List Nat)) : Prop :=
  ∀ xs ∈ C, ∀ c ∈ xs, ∃ ys ∈ C, ∃ x, x ∉ xs ∧ ys.Perm (x::xs.erase c)

def HasCore (A : Nat → Prop) (n k : Nat) : Prop :=
  ∃ C : List (List Nat), C≠[] ∧ (∀ xs∈C, Facet A n k xs) ∧ NoFreeRidge C

private theorem strictMove (x d : Nat) (hd : 0<d) :
    (x+d)*(x+d)+(x+d)*(x+d) < x*x+(x+d+d)*(x+d+d) := by
  have eq : (x+d)*(x+d)+(x+d)*(x+d)+(d*d+d*d) = x*x+(x+d+d)*(x+d+d) := by
    simp only [Nat.add_mul,Nat.mul_add]; omega
  have pos := Nat.mul_pos hd hd
  omega

theorem midpoint_strict {x y c : Nat} (bal : x+y = c+c) (ne : x≠c) :
    c*c+c*c < x*x+y*y := by
  by_cases lt : x<c
  · let d := c-x
    have hd : 0<d := by dsimp[d]; omega
    have hc : c=x+d := by dsimp[d]; omega
    have hy : y=x+d+d := by omega
    rw [hy,hc]
    exact strictMove x d hd
  · let d := c-y
    have hd : 0<d := by dsimp[d]; omega
    have hc : c=y+d := by dsimp[d]; omega
    have hx : x=y+d+d := by omega
    rw [hx,hc,Nat.add_comm ((y+d+d)*(y+d+d)) (y*y)]
    exact strictMove y d hd

private def mass2 (xs : List Nat) : Nat := (xs.map (fun b => b*b)).sum
private def energy (n : Nat) (xs : List Nat) : Nat :=
  mass2 xs + (n-xs.sum)*(n-xs.sum)

private theorem mass_perm {xs ys : List Nat} (p : xs.Perm ys) :
    mass2 xs = mass2 ys := (p.map (fun b => b*b)).sum_nat

private theorem maxmem {α : Type} (f : α→Nat) (C : List α) (hne:C≠[]) :
    ∃ xs∈C, ∀ ys∈C, f ys≤f xs := by
  induction C with
  | nil => contradiction
  | cons a l ih =>
    by_cases hn:l=[]
    · subst l; exact ⟨a,by simp,by simp⟩
    · obtain ⟨b,hb,largest⟩ := ih hn
      by_cases hab:f a ≤ f b
      · refine ⟨b,List.mem_cons_of_mem _ hb,?_⟩
        intro y hy; rcases List.mem_cons.mp hy with rfl|hy
        · exact hab
        · exact largest _ hy
      · refine ⟨a,by simp,?_⟩
        intro y hy; rcases List.mem_cons.mp hy with rfl|hy
        · omega
        · exact Nat.le_trans (largest _ hy) (by omega)

/-- A maximal-energy facet of *any* nonempty no-free-ridge family has an
actual distinct completion. This is the substantive exchange step. -/
theorem maximal_facet_completes {A : Nat → Prop} {n k : Nat} {C : List (List Nat)}
    (fac : ∀ xs∈C, Facet A n k xs) (core : NoFreeRidge C)
    {xs : List Nat} (hx : xs∈C) (hm : ∀ ys∈C, energy n ys≤energy n xs) :
    ∃ c, A c ∧ c∉xs ∧ xs.sum+c=n := by
  obtain ⟨_,_,_,c,hc,sc⟩ := fac xs hx
  refine ⟨c,hc,?_,sc⟩
  intro memc
  obtain ⟨ys,hy,x,hout,py⟩ := core _ hx c memc
  obtain ⟨_,_,_,d,_,sd⟩ := fac ys hy
  have px := List.perm_cons_erase memc
  have sx := px.sum_nat
  have sy := py.sum_nat
  simp only [List.sum_cons] at sx sy
  have nx : x≠c := by intro eq; exact hout (eq ▸ memc)
  have strict := midpoint_strict (x:=x) (y:=d) (c:=c) (by omega) nx
  have mx := mass_perm px
  have my := mass_perm py
  have mc : ∀ z zs, mass2 (z::zs) = z*z+mass2 zs := by intro z zs; rfl
  rw [mc] at mx my
  have largest := hm ys hy
  unfold energy at largest
  have rc : n-xs.sum=c := by omega
  have rd : n-ys.sum=d := by omega
  rw [rc,rd] at largest
  omega

private theorem core_to_good {A : Nat → Prop} {n k : Nat} (H : HasCore A n k) :
    Good A n (k+1) := by
  obtain ⟨C,nonempty,fac,core⟩ := H
  obtain ⟨xs,hx,hm⟩ := maxmem (energy n) C nonempty
  obtain ⟨c,hc,notmem,sm⟩ := maximal_facet_completes fac core hx hm
  obtain ⟨nd,len,mem,_⟩ := fac _ hx
  refine ⟨c::xs,List.nodup_cons.mpr ⟨notmem,nd⟩,by simp [len],?_,?_⟩
  · exact List.forall_mem_cons.mpr ⟨hc,mem⟩
  · simp only [List.sum_cons]; omega

private theorem good_to_core {A : Nat → Prop} {n k : Nat} (H : Good A n (k+1)) :
    HasCore A n k := by
  obtain ⟨w,nd,len,aw,sw⟩ := H
  let C := w.map (fun x => w.erase x)
  refine ⟨C,?_,?_,?_⟩
  · intro h
    have hh:=congrArg List.length h
    simp [C,len] at hh
  · intro xs hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    refine ⟨nd.erase a,?_,fun x hx => aw x (List.mem_of_mem_erase hx),a,aw a ha,?_⟩
    · rw [List.length_erase_of_mem ha,len]; omega
    · have z:=(List.perm_cons_erase ha).sum_nat
      simp only [List.sum_cons] at z; omega
  · intro xs hm c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    have hwc := List.mem_of_mem_erase hc
    have ca := (nd.mem_erase_iff.mp hc).1
    refine ⟨w.erase c,List.mem_map.mpr ⟨c,hwc,rfl⟩,a,nd.not_mem_erase,?_⟩
    have z := (List.perm_cons_erase ha).erase c
    simpa [List.erase_cons_tail (by simpa using Ne.symm ca : ¬(a==c)=true)] using z

/-- Exact incidence criterion, including k=0 (ordinary singleton) and
k=1 (the empty ridge). No basis assumption or asymptotic regularity. -/
theorem good_iff_ridgeCore (A : Nat → Prop) (n k : Nat) :
    Good A n (k+1) ↔ HasCore A n k := ⟨good_to_core,core_to_good⟩

#print axioms midpoint_strict
#print axioms maximal_facet_completes
#print axioms good_iff_ridgeCore

end Erdos338.FiberCore
