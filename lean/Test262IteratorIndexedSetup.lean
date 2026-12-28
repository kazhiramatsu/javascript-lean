import Test262IteratorIndexedCommands

/-!
Prototype comparison uses heap identity after allocation and lookup.
The borrowed method probes ToObject without accessing length. The
unbranded receiver inherits next but does not inherit a cursor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorIndexed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)

def rejected (h : World) (m : Method) (d : Datum) : Option World := do
  guard (loan h m)
  let (.typeError,t) ← Lineage.coerce StringCreation.boxes h (.primitive d) | none
  return t

theorem nullish {h m d z} (ok : rejected h m d = some z) :
    loan h m = true ∧ Lineage.coerce StringCreation.boxes h (.primitive d) = some (.typeError,z) := by
  obtain ⟨_,yes,rest⟩ := unpack ok
  obtain ⟨⟨exit,_⟩,ran,eq⟩ := unpack rest
  cases exit with
  | typeError => cases eq;exact ⟨guarded yes,ran⟩
  | _ => cases eq

def failures (h : World) : List (Method × Datum) → Option World
  | [] => some h
  | (m,x)::xs => do failures (← rejected h m x) xs

inductive Fails : World → List (Method × Datum) → World → Prop where
  | stop : Fails h [] h
  | cons : rejected h m x = some t → Fails t xs z → Fails h ((m,x)::xs) z

theorem failures_iff {h xs z} : failures h xs = some z ↔ Fails h xs z := by
  constructor
  · intro ok
    induction xs generalizing h with
    | nil => cases ok;exact .stop
    | cons a _ ih =>
      obtain ⟨_,_⟩ := a
      obtain ⟨_,one,rest⟩ := unpack ok
      exact .cons one (ih rest)
  · intro ok
    induction ok with
    | stop => rfl
    | cons first _ ih => exact repack first ih

def child (s : State) : Option World := do
  let (i,t) := s.active.heap.allocate (proto s.id)
  let (.typeError,w) ← request ordinary (replace s t) i | none
  return w.heap

theorem unbranded_child {s z} (ok : child s = some z) :
    let i := (s.active.heap.allocate (proto s.id)).1
    s.active.heap.node i = none ∧ z.node i = some (proto s.id) ∧ i ≠ s.id ∧
    Get getter z i nextKey (.object i) z.nodes.length (.normal (.object base.nextId),z) := by
  obtain ⟨⟨exit,w⟩,ran,eq⟩ := unpack ok
  cases exit with
  | typeError =>
    obtain ⟨hit,ne,rfl⟩ := unbranded ran
    cases eq
    exact ⟨s.active.heap.allocate_fresh (proto s.id),s.active.heap.node_allocate _,ne,hit⟩
  | _ => cases eq

def parent (h : World) (id : ObjectId) : Option (ObjectId × World) := do
  let (.normal (.object p),t) ← Lineage.objectGet StringCreation.boxes h (.object id) | none
  return (p,t)

theorem parent_of {h id p t} (ok : parent h id = some (p,t)) :
    ∃ o, h.node id = some o ∧ o.prototype = some p ∧ t = h := by
  obtain ⟨⟨exit,_⟩,ran,eq⟩ := unpack ok
  cases exit with
  | normal v =>
    cases v with
    | object i =>
      cases eq
      obtain ⟨o,stored,eq⟩ := Lineage.direct_iff.mp ran
      cases e : o.prototype <;> rw [e] at eq <;> cases eq
      exact ⟨_,stored,e,rfl⟩
    | _ => cases eq
  | _ => cases eq

def empty (h : World) (m : Method) : Option State := do
  let (a,t) ← array h []
  invoke t false a m

def reference (h : World) : Option (ObjectId × World) := do
  let s ← empty h .symbol
  parent s.active.heap s.id

def subject (h : World) (x : Option Datum) (m : Method) : Option State :=
  match x with
  | none => empty h m
  | some len =>
    let (a,t) := h.allocate (proto 0 [(Assign.lengthKey,.fresh (.primitive len))])
    invoke t true a m

def prepare (x : Option Datum) (m : Method) : Option (ObjectId × ObjectId × World) := do
  match x with
  | some _ =>
    let s ← subject initial x m
    let (p,t) ← reference s.active.heap
    return (s.id,p,t)
  | none =>
    let (p,t) ← reference initial
    let s ← subject t x m
    return (s.id,p,s.active.heap)

def checkParent (x : Option Datum) (m : Method) : Option World := do
  let (id,p,h) ← prepare x m
  let (actual,z) ← parent h id
  guard (decide (actual = p))
  return z

theorem compared {x m z} (ok : checkParent x m = some z) :
    ∃ i p o, prepare x m = some (i,p,z) ∧ z.node i = some o ∧ o.prototype = some p := by
  obtain ⟨⟨i,p,h⟩,made,rest⟩ := unpack ok
  obtain ⟨⟨actual,t⟩,read,rest⟩ := unpack rest
  obtain ⟨_,yes,eq⟩ := unpack rest
  obtain ⟨o,seen,target,rfl⟩ := parent_of read
  cases eq
  exact ⟨_,_,_,made,seen,target.trans (congrArg some (of_decide_eq_true (guarded yes)))⟩
end JsProof.Test262.IteratorIndexed
