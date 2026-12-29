import ObjectIteratorZipDenseMachine
import Test262IteratorZipRowsProbe
import ObjectArrayDescriptor

/-!
A list of fresh properties is tested in order on one object.
Writability uses the actual helper's replacement and restoration,
then configurability deletes the property. Distinct later keys are
still readable on the resulting heap.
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
open Classes.WithProperties (trial trip)
open IteratorZipRows (Memory asStore probeAll ProbedAll probe_all)

abbrev Cells := List (Key × V)

def Checkable (v : V) := ∃ t, trial v = some t

theorem text_ok (s : Text) : Checkable (.primitive (.text s)) := by
  let v : V := .primitive (.text s)
  let a := str "unlikelyValue"
  let b := str "unlikelyValue2"
  change ∃ t, (if v = a then some b else some a) = some t
  by_cases eq : v = a
  · exact ⟨b,ite_eq_left eq⟩
  · exact ⟨a,ite_eq_right eq⟩

theorem non_string (i : ObjectId) (b : Bool) :
    Checkable (.object i) ∧ Checkable (.primitive (.flag b)) ∧ Checkable .undef :=
  ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩⟩

def ValidCells (pairs : Cells) (obj : Object) : Prop :=
  (pairs.map Prod.fst).Nodup ∧
    ∀ pair ∈ pairs, ∃ s, pair.1 = .string s ∧ Checkable pair.2 ∧ obj.own pair.1 = some (.fresh pair.2)

def afterKey (obj : Object) (s : Text) (v test : V) :=
  ((obj.put (.string s) (.fresh test)).put (.string s) (.fresh v)).erase (.string s)

def afterTrip (h : Memory) (i : ObjectId) (obj : Object) (s : Text) (v test : V) : Memory :=
  {h with nodes := (trip (asStore h) i obj (.string s) v test true).nodes}

theorem trip_node {h : Memory} {i obj} (site : h.node i = some obj) (s v test) :
    (afterTrip h i obj s v test).node i = some (afterKey obj s v test) := by
  have base : (asStore h).node i = some obj := site
  let a := obj.put (.string s) (.fresh test)
  let b := a.put (.string s) (.fresh v)
  have w := Heap.node_setNode base a
  have restore := Heap.node_setNode w b
  exact Heap.node_setNode restore (b.erase (.string s))

private theorem key_seen {x : Key × V} {xs : Cells} (mem : x ∈ xs) :
    x.1 ∈ xs.map Prod.fst := by
  induction mem with
  | head _ => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem probe_sequence {pairs : Cells} {h : Memory} {i obj}
    (node : h.node i = some obj) (valid : ValidCells pairs obj) :
    ∃ t, probeAll i pairs h = some t := by
  induction pairs generalizing h obj with
  | nil => exact ⟨h,rfl⟩
  | cons head tail ih =>
    obtain ⟨k,v⟩ := head
    obtain ⟨distinct,valid⟩ := valid
    obtain ⟨s,key,⟨test,chosen⟩,own⟩ := valid (k,v) (.head _)
    change k = .string s at key
    cases key
    rw [List.map_cons,List.nodup_cons] at distinct
    have next : ValidCells tail (afterKey obj s v test) := by
      refine ⟨distinct.2,?_⟩
      intro p mem
      obtain ⟨a,key,ok,field⟩ := valid p (.tail _ mem)
      refine ⟨a,key,ok,?_⟩
      have other : p.1 ≠ .string s := by
        intro eq
        apply distinct.1
        change Key.string s ∈ tail.map Prod.fst
        rw [← eq]
        exact key_seen mem
      rw [afterKey,Object.own_erase_other _ other,Object.own_put_other _ other,
        Object.own_put_other _ other]
      exact field
    obtain ⟨t,ran⟩ := ih (trip_node node s v test) next
    have observed : IteratorZipRows.probe h i s v = some (afterTrip h i obj s v test) := by
      change obj.own (.string s) = some (.fresh v) at own
      rw [IteratorZipRows.probe,node]
      dsimp only [bind, Option.bind]
      rw [decide_eq_true own]
      change (do
        let test ← trial v
        pure (afterTrip h i obj s v test)) = _
      rw [chosen];rfl
    exact ⟨t,repack observed ran⟩

theorem probes {pairs : Cells} {h : Memory} {i obj}
    (node : h.node i = some obj) (valid : ValidCells pairs obj) :
    ∃ t, ProbedAll i pairs h t := by
  obtain ⟨t,ran⟩ := probe_sequence node valid
  exact ⟨t,probe_all ran⟩

end JsProof.Test262.IteratorZipBasic
