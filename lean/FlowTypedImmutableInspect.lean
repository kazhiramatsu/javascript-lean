import FlowLinearQuery
import FlowTypedImmutablePorts
import FlowTypedViewValidation

/-! The same returned view validates as an ordinary live result
of sufficient length. The rejection is due to immutable storage. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableCreateFlow
open TypedImmutableCreate (IteratorData State Memory Event operations start destination
  point one pair exhausted via ofItems clear)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Static (Context Frame)
open Objects.TypedArrays.Immutable.Machine (Pending)
open Flow.Linear (Code effect machine fetch)
open Flow (Runs)
open DataViewFlow (Trace)
open Values (Datum)
open ByteConversions (Column)
open TypedImmutableGate (full)
variable {ctx : Context} {h t : Memory} {d : IteratorData} {e : Element} {out : Pending State}
  {events : Column} {q : Frame} {p : TypedImmutableCreate.Program}
open TypedImmutableCreate (words logOf)
open Objects.TypedArrays.Static (inspected validateResult)
open Flow.Linear.Query (eval)
open Flow.TypedLocks (inspect)

def ordinary (e : Element) (d : IteratorData) (out : Pending State) :=
  let ops := operations d (destination e) e
  (Flow.TypedValidation.enter (ops.slots out.heap) (ops.load out.heap) out.value).bind fun result =>
    .done (inspected out.route.size result)

theorem live_iff : Trace (ordinary e d out) () (.normal (full e 2 1)) () ↔
    validateResult (operations d (destination e) e) out.heap out.route.size out.value =
      .normal (full e 2 1) := by
  rw [Trace,Flow.Linear.trace_iff,ordinary,Flow.Linear.sequence,Flow.TypedValidation.effect_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [effect,Option.some.injEq,Prod.mk.injEq,and_iff_left rfl]
  rfl

def lockCheck (e : Element) (x : Objects.Value) :=
  inspect (S := Memory) ⟨fun _ => TypedImmutableGate.slots e 2,fun _ => (destination e).load,
    fun _ => (destination e).locked⟩ .write x

theorem locked_iff : Trace (lockCheck e out.value) out.heap (.denied .immutable) out.heap ↔
    Objects.TypedArrays.Immutable.check (TypedImmutableGate.slots e 2) (destination e).load
      (destination e).locked .write out.value = .denied .immutable := by
  rw [Trace,lockCheck,Flow.TypedLocks.inspect_iff,and_iff_left rfl]

def labels : List Event → Code Unit Column
  | [] => .done []
  | x::xs => fetch x.word fun text => (labels xs).bind fun ys => .done (.text text :: ys)

theorem labels_eq (xs : List Event) : eval (labels xs) = words xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [labels,Flow.Linear.Query.lookup,words]
    cases x.word with
    | none => rfl
    | some name =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.Query.bind,ih]
      cases words xs <;> rfl

theorem log_iff : Trace (labels out.heap.extra.events) () events () ↔ logOf out = some events := by
  rw [Trace,Flow.Linear.Query.trace,labels_eq,logOf]

end JsProof.Test262.ImmutableCreateFlow
