import Test262IteratorZipBasicVerify

/-!
Allocate each row in the caller's heap. Result-object property
checks mutate that fresh pair while preserving the referenced row.
For prefix iterations the row itself must also pass all probes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipBasic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open Iteration.Zip (Mode atColumn)
open Iteration.Zip.Dense (Column Verdict)
open IteratorZipRows (Memory ProbedAll asStore probe probeAll probe_all)

theorem probe_frame {h t i j s v} (other : j ≠ i) (ok : probe h i s v = some t) :
    t.node j = h.node j := by
  obtain ⟨obj,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨test,_,ok⟩ := unpack ok
  cases ok
  change (Classes.WithProperties.trip (asStore h) i obj (.string s) v test true).node j =
    (asStore h).node j
  rw [Classes.WithProperties.trip,Heap.node_setNode_other _ other,
    Heap.node_setNode_other _ other,Heap.node_setNode_other _ other]

theorem frame {h t i j xs} (other : j ≠ i) (ok : probeAll i xs h = some t) :
    t.node j = h.node j := by
  induction xs generalizing h with
  | nil => cases ok; rfl
  | cons item tail ih =>
    obtain ⟨k,v⟩ := item
    cases k with
    | symbol => cases ok
    | string key =>
      obtain ⟨u,one,rest⟩ := unpack ok
      exact (ih rest).trans (probe_frame other one)

def Delivered (keyed : Bool) (vs : List V) (inspect : Prop) : Prop :=
  Layout keyed vs ∧ ∀ h : Memory,
    let row := h.allocate (shape keyed vs)
    let v := Objects.Value.object row.1
    let result := IteratorResult.create row.2 0 v false
    h.node row.1 = none ∧
    (∀ prev obj, h.node prev = some obj → row.1 ≠ prev) ∧
    CheckedPair v false ∧
    (∀ call, Get call result.2 result.1 IteratorResult.valueKey (.object result.1) 1
      (.normal v,result.2)) ∧
    ∃ after, ProbedAll result.1 (Pairs v false) result.2 after ∧
      after.node row.1 = some (shape keyed vs) ∧
      (inspect → ∃ t, ProbedAll row.1 (fields keyed vs) after t)

theorem deliver {keyed vs} {inspect : Prop} (ok : Layout keyed vs)
    (labels : inspect → ∀ v ∈ vs, Checkable v) : Delivered keyed vs inspect := by
  refine ⟨ok,?_⟩
  intro h
  let obj := shape keyed vs
  let i := (h.allocate obj).1
  let s := (h.allocate obj).2
  let v := Objects.Value.object i
  let j := (IteratorResult.create s 0 v false).1
  have nonce : h.node i = none := h.allocate_fresh obj
  have fresh : s.node i = some obj := h.node_allocate obj
  have stored := IteratorResult.created s 0 v false
  have different : i ≠ j := by
    intro same
    have old : s.node j = none := stored.1
    rw [← same] at old
    cases old.symm.trans fresh
  have supported : Checkable v := (non_string i false).1
  obtain ⟨after,ran⟩ := probe_sequence stored.2.1 (pair_valid supported false)
  have retained : after.node i = some obj := (frame different ran).trans (stored.2.2.1 _ _ fresh)
  refine ⟨nonce,?_,pair_checked supported false,fun call => (stored.reads call).1,
    after,probe_all ran,retained,fun yes => ok.probed (labels yes) after i retained⟩
  intro prev original present eq
  have same : i = prev := eq
  rw [← same] at present
  cases nonce.symm.trans present

end JsProof.Test262.IteratorZipBasic
