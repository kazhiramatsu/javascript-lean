import Test262ArrayConcatProtoRealm

/-!
Resolve the constructor prototype or the named subject before every
assignment and delete. Ordinary indexed assignment preserves an own
length descriptor, including its absence.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatProto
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
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open Defaults (Formal arity)

def Ref.base (kind : Kind) (h : Memory) (r : Ref) :=
  if r.inherited then checkedField h kind.ctor protoKey (.object kind.proto)
  else checkedField h global (key kind.name) (.object control)

def Ref.ready (kind : Kind) (h : Memory) (r : Ref) :=
  r.base kind h && (r.slot != .spread ||
    checkedField h symbolCtor (key "isConcatSpreadable") (.symbol spread))

def Ref.Resolved (kind : Kind) (h : Memory) (r : Ref) :=
  (if r.inherited then Reads h kind.ctor protoKey (.object kind.proto)
   else Reads h global (key kind.name) (.object control)) ∧
  (r.slot = .spread → Reads h symbolCtor (key "isConcatSpreadable") (.symbol spread))

theorem resolved {kind h r} (ok : Ref.ready kind h r = true) : r.Resolved kind h := by
  obtain ⟨target,computed⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · unfold Ref.base at target
    cases useProto : r.inherited <;> rw [useProto] at target <;> exact checked_get target
  · intro symbol
    rw [symbol] at computed
    exact checked_get computed

def Slot.update (h : Memory) (i : Nat) (d : Datum) : Slot → Option Memory
  | .index n => OrdinaryIndex.put IteratorCells.invoke h i n (.primitive d)
  | k => setValue h i k.key (.primitive d)

def Slot.Updated (h : Memory) (i : Nat) (d : Datum) (t : Memory) : Slot → Prop
  | .index n => OrdinaryIndex.Stored IteratorCells.invoke h i n (.primitive d) t
  | k => Set IteratorCells.invoke h i k.key (.primitive d) (.object i)
      h.nodes.length (.normal true,t)

theorem updated {k h i d t} (ok : Slot.update h i d k = some t) : k.Updated h i d t := by
  cases k with
  | index => exact OrdinaryIndex.put_iff.mp ok
  | _ => exact assigned ok

theorem unchanged_size {n h i d t o}
    (ok : Slot.Updated h i d t (.index n)) (obj : h.node i = some o) :
    ∃ z, t.node i = some z ∧ z.own lengthKey = o.own lengthKey ∧
      z.prototype = o.prototype ∧ z.extensible = o.extensible :=
  OrdinaryIndex.Filled.preserves (.more ok .nil) obj

def Ref.write (kind : Kind) (h : Memory) (d : Datum) (r : Ref) : Option Memory := do
  guard (r.ready kind h)
  r.slot.update h (r.target kind) d

def Ref.erase (kind : Kind) (h : Memory) (r : Ref) : Option Memory := do
  guard (r.ready kind h)
  let (.normal true,t) ← Deletion.remove h (r.target kind) r.slot.key | none
  return t

theorem wrote {k h r d t} (ok : Ref.write k h d r = some t) :
    r.Resolved k h ∧ r.slot.Updated h (r.target k) d t := by
  obtain ⟨_,ready,ok⟩ := unpack ok
  exact ⟨resolved (guarded ready),updated ok⟩

theorem erased {k h r t} (ok : Ref.erase k h r = some t) :
    r.Resolved k h ∧ Deletion.Removed h (r.target k) r.slot.key (.normal true,t) := by
  obtain ⟨_,ready,ok⟩ := unpack ok
  obtain ⟨⟨status,_⟩,deleted,ok⟩ := unpack ok
  cases status with
  | normal b =>
    cases b <;> cases ok
    exact ⟨resolved (guarded ready),Deletion.remove_iff.mp deleted⟩
  | _ => cases ok
end JsProof.Test262.ArrayConcatProto
