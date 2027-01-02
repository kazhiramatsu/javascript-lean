import JModelImmutableMachine
import FlowDataViewOrder
import Test262TypedImmutableDataView

/-!
For setters the immutable check interposes between the brand check and
the offset conversion. Permitted accesses use the standard DataView
order, observing the capacity only after any user conversions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableDataViewGate
open Test262 Test262.TypedImmutableDataView Objects
open Objects.DataViews (Format Slot Access Conversions Operation Slots)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open DataViewFlow (Coerce Converts)
variable {S A : Type} {h t : S} {table : Slots} {frozen : Gate.Protected S}
  {x : Objects.Value} {op : Operation} {c : Conversions S}
  {idx : Coerce S Nat} {val : Coerce S Objects.Value} {a : Except Gate.Reason Access}

def permit (table : Slots) (frozen : Gate.Protected S) (x : Objects.Value)
    (op : Operation) (c : Conversions S) (idx : Coerce S Nat)
    (val : Coerce S Objects.Value) : Code S (Except Gate.Reason Access) :=
  .read fun s => match DataViews.read table x with
  | none => .done (.error (.ordinary .brand))
  | some (_,v) =>
    if op.write && frozen s v.buffer then .done (.error .immutable)
    else (DataViewFlow.ordered table x op c idx val).bind fun
      | .error reason => .done (.error (.ordinary reason))
      | .ok access => .done (.ok access)

theorem effect_eq (index : Converts idx c.index) (value : Converts val (c.value op.format.big)) :
    effect (permit table frozen x op c idx val) h =
      some (Gate.enter table frozen x op c h) := by
  rw [permit,effect,Gate.enter]
  cases DataViews.read table x with
  | none => rfl
  | some hit =>
    obtain ⟨id,v⟩ := hit
    dsimp only
    cases op.write && frozen h v.buffer with
    | true => rfl
    | false =>
      rw [ite_eq_right (by decide),Flow.Linear.sequence,
        DataViewFlow.ordered_eq index value]
      cases DataViews.prepare table x op c h with
      | mk result => cases result <;> rfl

def hook (f : DataViews.Conversion S A) : Coerce S A :=
  .action (fun s => some (f s)) "conversion"

theorem converted (f : DataViews.Conversion S A) : Converts (hook f) f :=
  fun h => Flow.Linear.action _ _ h

def check (table : Slots) (frozen : Gate.Protected S) (x : Objects.Value)
    (op : Operation) (c : Conversions S) :=
  permit table frozen x op c (hook c.index) (hook (c.value op.format.big))

theorem exact_iff :
    Ends (check table frozen x op c) h a t ↔ Gate.Enters table frozen x op c h (a,t) := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,check,effect_eq (converted _) (converted _),
    Option.some.injEq,Gate.enter_iff]

theorem denied {v : Slot} {i : ObjectId}
    (hit : DataViews.read table x = some (i,v))
    (write : op.write = true) (closed : frozen h v.buffer = true) :
    Ends (permit table frozen x op c idx val) h (.error .immutable) h := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,permit,effect,hit]
  dsimp only
  rw [write,closed]
  rfl

end JsProof.JSCert.Registered.ImmutableDataViewGate
