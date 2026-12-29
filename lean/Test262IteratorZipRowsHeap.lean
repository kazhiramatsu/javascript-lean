import Test262IteratorZipRowsSyntax

/-!
Create columns in source order. Accessor bodies remain dormant until
Get. A fresh result of an input getter always receives a fresh array
identity. The optional inherited throwing accessor stays on its parent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipRows
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

def dense (h : Memory) (xs : List V) : Option (V × Memory) := do
  let obj ← Arrays.literal (some arrayProto) (xs.map some)
  let (id,t) := h.allocate obj
  return (.object id,t)

def value (h : Memory) : Source → Option (V × Memory)
  | .array xs => dense h xs
  | .boxed str =>
    let o : Object := {prototype := some stringProto, properties :=
      (lengthKey,.data (num str.length) false false false)::Assign.stringEntries 0 str}
    let (id,t) := h.allocate o
    some (.object id,save t {data t with strings := (id,str)::(data t).strings})
  | .omitted => some (.undef,h)
  | .getter _ => none

def sequence : List Source → Memory → Option (List V × Memory)
  | [],h => some ([],h)
  | x::xs,h => do
    let (v,s) ← value h x
    let (vs,t) ← sequence xs s
    return (v::vs,t)

def closure (h : Memory) (g : Getter) : ObjectId × Memory :=
  let (f,t) := h.allocate routine
  (f,save t {data t with getters := (f,g)::(data t).getters})

def descriptor (h : Memory) (col : Column) : Option (Descriptor × Memory) := do
  if let .getter g := col.source then
    let (f,t) := closure h g
    return (.accessor (some f) none col.enumerable col.configurable,t)
  let (v,t) ← value h col.source
  return (.data v col.writable col.enumerable col.configurable,t)

def parent (h : Memory) : Parent → Option ObjectId × Memory
  | .root => (some 0,h)
  | .absent => (none,h)
  | .raises k =>
    let (f,s) := closure h ⟨none,.none,none⟩
    let (p,t) := s.allocate (root.put k (.accessor (some f) none true true))
    (some p,t)

def members : List Column → Object → Memory → Option (ObjectId × Memory)
  | [],obj,h => some (h.allocate obj)
  | c::cs,obj,h => do
    guard (obj.own c.name).isNone
    let (desc,t) ← descriptor h c
    let o ← Properties.define obj c.name (.full desc)
    members cs o t

def build (h : Memory) : Input → Option (ObjectId × Memory)
  | .positional xs _ => do
    let (entries,t) ← sequence xs h
    let (.object i,u) ← dense t entries | none
    return (i,u)
  | .named p cs =>
    let (proto,t) := parent h p
    members cs {prototype := proto} t

def edit (h : Memory) (self : ObjectId) : Edit → Option Memory
  | .none => some h
  | .delete k => do
    let (.normal true,t) ← Deletion.remove h self k | none
    return t
  | .enumerable k b => do
    let o ← h.node self
    let updated ← Properties.define o k {enumerable := some b}
    return h.setNode self updated
  | .addNull k => do
    let o ← h.node self
    guard (o.own k).isNone
    let (.normal true,t) ← Objects.set (fun _ _ _ u => stuck u)
      h self k (.primitive .null) (.object self) h.nodes.length | none
    return t

theorem delete_ran {h t self k} (ok : edit h self (.delete k) = some t) :
    Deletion.Removed h self k (.normal true,t) := by
  obtain ⟨⟨status,u⟩,ran,eq⟩ := unpack ok
  cases status with
  | normal b =>
    cases b <;> cases eq
    exact Deletion.remove_iff.mp ran
  | _ => cases eq

theorem edited {h t self k b} (ok : edit h self (.enumerable k b) = some t) :
    ∃ old updated, h.node self = some old ∧
      Properties.Applied old k {enumerable := some b} updated ∧ t.node self = some updated := by
  obtain ⟨old,fetch,eq⟩ := unpack ok
  obtain ⟨updated,step,eq⟩ := unpack eq
  cases eq
  exact ⟨_,_,fetch,Properties.define_iff.mp step,Heap.node_setNode fetch updated⟩

end JsProof.Test262.IteratorZipRows
