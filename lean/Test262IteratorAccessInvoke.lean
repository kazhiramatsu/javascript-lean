import Test262IteratorAccessHooks

/-!
The methods share a GetIteratorDirect operation even when borrowed
from Iterator.prototype via the ordinary Function.prototype.call.
Only that acquisition reads the outer receiver's next property.
Subsequent helper transitions keep the resulting Record.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)
open IteratorTrace (bump localValue setLocal dispatch createHelper)
open IteratorStream (completed complete_ok)
open Iteration.Guard (Limit Validated)
open IteratorTrace (required expose)

def eager (ctx : Context) (h : Memory) (r : Record) (op : Iteration.Eager.Op) : Option Response :=
  (Iteration.Eager.drive (hooks ctx) r h ⟨op,0⟩ 24).map expose

theorem eager_iff {ctx h r op out} :
    eager ctx h r op = some out ↔
    ∃ n z, n ≤ 24 ∧ Iteration.Eager.Reaches (hooks ctx) r h ⟨op,0⟩ n z ∧ out = expose z := by
  constructor
  · intro ok
    unfold eager at ok
    cases got : Iteration.Eager.drive (hooks ctx) r h ⟨op,0⟩ 24 with
    | none => rw [got] at ok; cases ok
    | some z =>
      rw [got] at ok
      cases ok
      obtain ⟨n,le,trace⟩ := Iteration.Eager.drive_iff.mp got
      exact ⟨n,z,le,trace,rfl⟩
  · rintro ⟨_,_,le,trace,rfl⟩
    rw [eager,trace.run le]
    rfl

def start (args : Input) (h : Memory) (r : Record) (m : Method) (k : Option Limit) :
    Option Response := do
  if m.suspends then
    IteratorTrace.start h r args.seed m args.arg k
  else
    let op ← match m,args.arg with
      | .every,.object fn => some (Iteration.Eager.Op.every fn)
      | .some,.object fn => some (.someTrue fn)
      | .find,.object fn => some (.find fn)
      | .forEach,.object fn => some (.forEach fn)
      | .reduce,.object fn => some (.reduce fn args.seed)
      | .toArray,_ => some (.collect [])
      | _,_ => none
    eager args.ctx h r op


def lookup (r : Receiver) := if r.getter.borrowed then iterProto else r.owner

def invoke (r : Receiver) (h : Memory) (op : Operation) : Option (Context × V × Memory) := do
  guard (decide (localValue h r.getter.name = some (.object r.owner)))
  guard (decide (staticRead h (lookup r) (key op.method.label) = some (.object op.method.id)))
  let a := argument r h op.arg
  let (.normal (k,record),t) ← Iteration.Guard.enter (context a.ctx) .fixed
    (required op.method) a.heap a.arg (.object r.owner) | none
  let (.normal v,z) ← start a t record op.method k | none
  guard (!(data z).invalid)
  return (a.ctx,v,z)

def Invoked (r : Receiver) (h : Memory) (op : Operation) (ctx : Context) (v : V) (z : Memory) :=
  localValue h r.getter.name = some (.object r.owner) ∧
  Get (call ctx) h (lookup r) (key op.method.label) (.object (lookup r))
    h.nodes.length (.normal (.object op.method.id),h) ∧
  ∃ a k u record t, argument r h op.arg = a ∧ ctx = a.ctx ∧
    Validated (context ctx) .fixed a.heap a.arg (required op.method) (.normal k,u) ∧
    Iteration.Captured (hooks ctx) u r.owner (.normal record,t) ∧
    start a t record op.method k = some (.normal v,z) ∧ (data z).invalid = false

theorem invoked {r h op ctx v z} (ok : invoke r h op = some (ctx,v,z)) :
    Invoked r h op ctx v z := by
  obtain ⟨_,receiver,rest⟩ := unpack ok
  obtain ⟨_,method,rest⟩ := unpack rest
  obtain ⟨⟨exit,t⟩,entered,rest⟩ := unpack rest
  cases exit with
  | normal pair =>
    obtain ⟨k,record⟩ := pair
    obtain ⟨⟨status,w⟩,ran,rest⟩ := unpack rest
    cases status with
    | normal val =>
      obtain ⟨_,valid,eq⟩ := unpack rest
      cases eq
      obtain ⟨u,prepared,captured⟩ := Iteration.Guard.captured_only_after_success
        (Iteration.Guard.enter_iff.mp entered)
      exact ⟨of_decide_eq_true (guarded receiver),
        IteratorPlan.static_get (of_decide_eq_true (guarded method)) _,
        _,k,u,record,t,rfl,rfl,prepared,captured,ran,IteratorTrace.false_of_guard valid⟩
    | _ => cases rest
  | _ => cases rest
end JsProof.Test262.IteratorAccess
