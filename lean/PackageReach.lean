import PackageGraph
import PackageLists

/-!
An accepted module must have a finite chain of actual import declarations
from a manifest route. Each such module contributes every declaration,
including private functions, to the single program checked by the kernel.
-/
set_option backward.match.sparseCases false

namespace JsProof.Package

open Linked (UnitSource Import qualify reachable)

inductive Loaded (routes : Routes) (units : List SourceUnit) : String → Prop where
  | root {key file} : (key,file) ∈ routes → Loaded routes units file
  | step {u a} : u ∈ units → Loaded routes units u.body.file →
      a ∈ u.body.imports → Loaded routes units a.file

variable {routes : Routes} {units : List SourceUnit} {raw : String} {i : Image}

private theorem Rows.contains {xs : List String} {k : String} (h : xs.contains k = true) : k ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.contains_cons,Bool.or_eq_true] at h
    rcases h with m | n
    · exact List.mem_cons.mpr (.inl (of_decide_eq_true m))
    · exact .tail _ (ih n)

private theorem seen {xs : List String}
    (valid : ∀ name ∈ xs, Loaded routes units name) (n : Nat) :
    ∀ name ∈ reachable (units.map SourceUnit.body) n xs, Loaded routes units name := by
  induction n generalizing xs with
  | zero => exact valid
  | succ n ih =>
    intro name h
    rw [reachable] at h
    dsimp only at h
    split at h
    · exact valid name h
    · refine ih ?_ name h
      intro key mem
      rcases List.mem_append.mp (Rows.dedup.mp mem) with old | extra
      · exact valid key old
      obtain ⟨unit,row,fromUnit⟩ := Rows.flattened extra
      obtain ⟨u,hu,rfl⟩ := Rows.mapped row
      split at fromUnit
      · rename_i known
        obtain ⟨edge,e,rfl⟩ := Rows.mapped fromUnit
        exact .step hu (valid _ (Rows.contains known)) e
      · cases fromUnit

theorem loaded (bound : Bound raw i) (u) (h : u ∈ i.units) :
    Loaded i.routes i.units u.body.file := by
  have inSeen := Rows.contains (Rows.every bound.reached u h)
  refine seen (routes:=i.routes) (units:=i.units) (xs:=roots i.routes)
    ?_ i.units.length _ inSeen
  intro file m
  obtain ⟨⟨key,path⟩,entry,eq⟩ := Rows.mapped (Rows.dedup.mp m)
  cases eq
  exact .root entry

theorem unique (one : Bound raw i) (two : Bound raw j) : i = j :=
  Except.ok.inj (one.source.symm.trans two.source)

theorem functions (bound : Bound raw i) (ok : Verified raw) :
    ∀ f ∈ i.graph.program, Valid i.graph.program f := by
  obtain ⟨j,b,h⟩ := ok
  cases unique bound b
  exact h

theorem complete (bound : Bound raw i) (ok : Verified raw)
    (u) (mem : u ∈ i.units) (f) (decl : f ∈ u.body.declarations) :
    ∃ g, lookup i.graph.program (qualify u.body.file f.name) = some g ∧
      Valid i.graph.program g := by
  have hit := Rows.every (Rows.every bound.included u mem) f decl
  obtain ⟨g,found⟩ := Rows.found hit
  exact ⟨g,found,functions bound ok g (List.mem_of_find?_eq_some found)⟩

theorem entry (bound : Bound raw i) (r) (h : r ∈ i.routes) :
    ∃ a ∈ i.api, a.subpath = r.1 ∧ a.file = r.2 := by
  obtain ⟨a,p,b⟩ := Rows.witness (Rows.every bound.exports r h)
  rw [Bool.and_eq_true] at b
  obtain ⟨x,y⟩ := b
  exact ⟨a,p,of_decide_eq_true x,of_decide_eq_true y⟩

end JsProof.Package
