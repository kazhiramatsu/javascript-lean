import ObjectArrayDescriptor
import Test262ArrayCopyOrderRead

/-!
One closure environment per receiver. Each getter has a fresh function
identity. A setter is installed only when present in the descriptor.
Numeric definitions on arrays use Array exotic DefineOwnProperty.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCopyOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArrayCopy (Call normal Produced range resolved method compare)

structure Closure where
  id : ObjectId
  setter : Option ObjectId
  code : Getter

abbrev Table := List Closure

structure Frame where
  heap : Memory
  table : Table := []

def storage := key "zerothElementStorage"

def bind (h : Memory) (code : Getter) (set : Bool) : Closure × Memory :=
  let (fn,t) := h.allocate ArrayAt.fn
  if set then
    let (s,u) := t.allocate ArrayAt.fn
    (⟨fn,some s,code⟩,u)
  else (⟨fn,none,code⟩,t)

def Closure.attrs (c : Closure) :=
  let a := ArrayIncludes.attr c.id
  match c.setter with
  | none => a
  | some i => a.put Properties.Field.setter.key (.fresh (.object i))

def Closure.fields (c : Closure) : Properties.Fields :=
  {getter := some (some c.id),setter := c.setter.map some}

def Closure.hooks (c : Closure) : Properties.Hooks State :=
  ⟨IteratorCells.invoke,fun _ i => decide (i = c.id ∨ c.setter = some i)⟩

def define (c : Closure) (h : Memory) (k : Nat) : Option Memory := do
  let (id,u) := h.allocate c.attrs
  let (.normal d,v) ← Properties.toDescriptor c.hooks u u.nodes.length (.object id) | none
  guard (decide (d = c.fields))
  let o ← v.node source
  let (n,w) ← Arrays.lengthOf o
  let next ← Arrays.element o n w (indexKey k) d
  return v.setNode source next

def Defined (c : Closure) (h : Memory) (k : Nat) (t : Memory) : Prop :=
  let (id,u) := h.allocate c.attrs
  ∃ v o n w next, Properties.Converts c.hooks id u.nodes.length u {} Properties.order
      (.normal c.fields,v) ∧ v.node source = some o ∧ Arrays.lengthOf o = some (n,w) ∧
    Arrays.Element o n w (indexKey k) c.fields next ∧ t = v.setNode source next

theorem defined {c h k t} (ok : define c h k = some t) : Defined c h k t := by
  obtain ⟨⟨status,v⟩,converted,rest⟩ := unpack ok
  cases status with
  | normal d =>
    obtain ⟨_,same,rest⟩ := unpack rest
    cases of_decide_eq_true (guarded same)
    obtain ⟨_,node,rest⟩ := unpack rest
    obtain ⟨⟨_,_⟩,len,rest⟩ := unpack rest
    obtain ⟨_,made,last⟩ := unpack rest
    cases last
    exact ⟨v,_,_,_,_,Properties.convert_iff.mp converted,node,len,Arrays.element_iff.mp made,rfl⟩
  | _ => cases rest

def install (env : Frame) (d : Definition) : Option Frame := do
  let (closure,t) := bind env.heap d.get d.set
  return ⟨← define closure t d.slot,closure::env.table⟩

def property (env : Frame) (p : Property) : Option Frame := do
  let o ← env.heap.node source
  match p with
  | .length n =>
    return ⟨env.heap.setNode source (o.put lengthKey (.fresh (num n))),env.table⟩
  | .entry i v =>
    return ⟨env.heap.setNode source (o.put (indexKey i) (.fresh (.primitive v))),env.table⟩
  | .observe i code =>
    let (f,t) := bind env.heap code false
    let a := o.put (indexKey i) (.accessor (some f.id) none true true)
    return ⟨t.setNode source a,f::env.table⟩

def Case.setup (c : Case) : Option Frame := do
  let h := ArrayCopy.initial c.call.method plain (literal []) plain
  match c.input with
  | .record ps => ps.foldlM property {heap:=h}
  | .array xs saved defs =>
    let t := h.setNode source (literal xs)
    if saved then
      let v ← Indexed.read t source (indexKey 0)
      let z := t.setNode global (variableSlot plain storage v)
      return ← defs.foldlM install {heap:=z}
    defs.foldlM install {heap:=t}

theorem fresh_getter (h : Memory) (code : Getter) (s : Bool) :
    let pair := bind h code s
    h.node pair.1.id = none ∧ pair.2.node pair.1.id = some ArrayAt.fn ∧
      pair.1.code = code ∧ pair.1.setter.isSome = s := by
  cases s
  · exact ⟨h.allocate_fresh ArrayAt.fn,h.node_allocate ArrayAt.fn,rfl,rfl⟩
  · exact ⟨h.allocate_fresh ArrayAt.fn,Heap.allocate_preserves (h.node_allocate ArrayAt.fn) ArrayAt.fn,rfl,rfl⟩
end JsProof.Test262.ArrayCopyOrder
