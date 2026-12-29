import Test262TypedSetOffsetSyntax
import Test262TypedSetOffsetCoerce

/-!
SetTypedArrayFromArrayLike. Keep the original ToObject identity, the
ordinary length and indexed property reads and all target edits. Each
successful replay has concrete byte effects for both endian choices.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout target targetId)
open KeyedTable.Read (Reader take text datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family binding same finish)
open TypedSetStore (Hooks State Memory)
open TypedArrays.Transfer (Context End Ops Runs)
open TypedSetStore (Concrete Representative image)
open DataViews (Bytes)

def ordinary (record : Bool) (xs : Column) : Object :=
  let values := xs.map fun v => some (Objects.Value.primitive v)
  if record then
    {prototype:=some 2,properties:=(Assign.lengthKey,.fresh (num xs.length))::Arrays.cells 0 values}
  else Arrays.build (some 7) xs.length values

def Row.context (r : Row) : Context := ⟨target,.object 0,r.offset.value⟩

def Row.ops (r : Row) (k : Family) :=
  TypedSetStore.ops k r.initial.length r.offset.hooks

def Row.evaluate (r : Row) (k : Family) (o : Object) :=
  TypedArrays.Transfer.run r.context (r.ops k) 45 (r.offset.heap o) .start

def Row.accepted (r : Row) (k : Family) (o : Object) (z : End (State Trace)) : Bool :=
  decide (z.phase = .result ∧ z.status = .normal ∧ z.heap.extra.data = r.offset.calls ∧
    z.heap.extra.detached = false ∧ z.heap.node 0 = some o ∧
    image r.initial z.heap.extra.edits = r.expected) &&
  TypedSetStore.admitted k r.initial z.heap.extra.edits

def Row.plain (r : Row) (k : Family) (o : Object) :=
  (r.evaluate k o).any (r.accepted k o)

structure Ordinary (r : Row) (k : Family) (o : Object) (e : Element) (f : Factory) : Prop where
  receiver : Representative (r.ops k) r.initial.length e f
  calls : ∃ z : End (State Trace),
    Runs r.context (r.ops k) (r.offset.heap o) .start z ∧
    z.phase = .result ∧ z.status = .normal ∧ z.heap.extra.data = r.offset.calls ∧
    z.heap.extra.detached = false ∧ z.heap.node 0 = some o ∧
    image r.initial z.heap.extra.edits = r.expected ∧
    Concrete r.initial z.heap.extra.edits e f

theorem ordinary_run {k : Family} {e : Element} {half : Bool} {f : Factory}
    {flags : Features} {r : Row} {o : Object} (ok : r.plain k o = true)
    (group : k ≠ .all) (seen : e ∈ k.elements half) (chosen : f ∈ factories .mutable flags) :
    Ordinary r k o e f := by
  rw [Row.plain] at ok
  cases run : r.evaluate k o with
  | none => rw [run] at ok;cases ok
  | some z =>
    rw [run] at ok
    change r.accepted k o z = true at ok
    rw [Row.accepted,Bool.and_eq_true,decide_eq_true_eq] at ok
    have bytes := TypedSetStore.concrete ok.2 seen chosen
    obtain ⟨⟨phase,status,effects,active,retained,same⟩,_⟩ := ok
    exact ⟨TypedSetStore.represented _ group seen bytes.length,z,
      TypedArrays.Transfer.sound (n:=45) run,phase,status,effects,active,retained,same,bytes⟩
end JsProof.Test262.TypedSetOffset
