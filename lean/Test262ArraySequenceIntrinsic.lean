import Test262ArraySequenceSyntax

/-!
The ordinary target in the Test262 isConstructor helper receives
Array as newTarget. Its fresh object inherits from Array.prototype
without receiving array internal slots. The subsequent new Array()
operation creates a separate empty array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySequence
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorBuild.Id (root arrayProto arrayCtor)
open ArrayOf (initial globalId)
open Assign (lengthKey indexKey)
open CountedLoop (Declared Runs Finished Along value)
open TopLevel (Env)
open Arrays

set_option exponentiation.threshold 4096
abbrev Memory := ArrayOf.Memory

def protoKey := key "prototype"
def counter := key "i"
def start : Env := { target:=ArrayOf.global }

def arrayBinding (h : Memory) :=
  (∀ call, Get call h globalId (key "Array") (.object globalId) 1
    (.normal (.object arrayCtor),h)) ∧
  ArrayOf.isConstructor h (.object arrayCtor) = true ∧
  (∀ call, Get call h arrayCtor protoKey (.object arrayCtor) 1
    (.normal (.object arrayProto),h))

theorem current : arrayBinding initial :=
  ⟨fun call => (ArrayOf.selected call).1,rfl,fun _ => get_iff.mpr rfl⟩

def Created (h : Memory) (o : Object) (id : ObjectId) (t : Memory) :=
  h.allocate o = (id,t) ∧ h.node id = none ∧ t.node id = some o ∧
    ∀ j old, h.node j = some old → t.node j = some old

theorem created (h : Memory) (o : Object) : Created h o h.nodes.length (h.allocate o).2 :=
  ⟨rfl,h.allocate_fresh o,h.node_allocate o,fun _ _ hit => Heap.allocate_preserves hit _⟩

inductive Called (h : Memory) (args : List V) : Bool → Object → ObjectId → Memory → Prop where
  | construct : arrayBinding h → Constructs (some arrayProto) args (some o) → Created h o i t →
      Called h args true o i t
  | invoke : Called h args true o i t → Called h args false o i t

theorem call {args o} (ctor : Bool)
    (ok : Constructs (some arrayProto) args (some o)) :
    ∃ i t, Called initial args ctor o i t := by
  refine ⟨initial.nodes.length,(initial.allocate o).2,?_⟩
  cases ctor
  · exact .invoke (.construct current ok (created initial o))
  · exact .construct current ok (created initial o)

def provisional : Object := {prototype:=some arrayProto}

def Probe (expected : Bool) :=
  arrayBinding initial ∧
  ArrayOf.isConstructor initial (.object IteratorBuild.Id.ctor) = true ∧
  (∃ empty, literal (some arrayProto) [] = some empty ∧ lengthOf empty = some (0,true)) ∧
  ∃ i t j u, Created initial provisional i t ∧ expected = true ∧
    Called t [] true (build (some arrayProto) 0 []) j u ∧ i ≠ j ∧ u.node i = some provisional

theorem probe_iff {expected : Bool} : expected = true ↔ Probe expected := by
  constructor
  · intro ok
    let t := (initial.allocate provisional).2
    let arr := build (some arrayProto) 0 []
    have bound : arrayBinding t :=
      ⟨fun _ => get_iff.mpr rfl,rfl,fun _ => get_iff.mpr rfl⟩
    have call : Called t [] true arr t.nodes.length (t.allocate arr).2 :=
      .construct bound (construct_iff.mp (construct_empty _)) (created t arr)
    exact ⟨current,rfl,⟨arr,rfl,rfl⟩,_,_,_,_,created initial provisional,ok,call,
      by decide,Heap.allocate_preserves (initial.node_allocate provisional) arr⟩
  · rintro ⟨_,_,_,_,_,_,_,_,ok,_⟩
    exact ok

theorem no_setter {i : Nat} (small : i < maxLength) :
    Search initial arrayProto (indexKey i) 2 none := by
  have ne : indexKey i ≠ key "constructor" := by
    intro same
    have idx := indexKey_parses small
    rw [same] at idx
    cases idx
  have absent : (build (some root) 0 []).own (indexKey i) = none :=
    (Sparse.initial (Powers.plan (some root))).absent (Nat.zero_le i) small
  refine .parent (o:=IteratorBuild.inherited (build (some root) 0 []) arrayCtor) rfl ?_ rfl
    (.missing (o:=IteratorBuild.inherited {} IteratorBuild.Id.objectCtor) rfl ?_ rfl)
  · rw [IteratorBuild.inherited,Object.own_put_other _ ne]
    exact absent
  · rw [IteratorBuild.inherited,Object.own_put_other _ ne]
    rfl
end JsProof.Test262.ArraySequence
