import FlowDataViewBind
import Test262DataViewConversions

/-!
Concrete argument hooks. A toString hook is reached only after
valueOf returned the receiver. A throwing hook records its own calls
and allocates exactly the error object that becomes the thrown value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewFlow
open Objects Objects.DataViews Flow.Linear
open Flow
open TypedArrayBrands (Store Buffer Allocation V)
open DataViewRange (State Arg Init Hook)
variable {h k : State}
variable {S A B C E : Type} {s t u : S}


def note (obj : ObjectId) (key : Hook) : Code State Unit :=
  .read fun h => .write {h with invoked := (obj,key)::h.invoked} (.done ())

def invokeHook (obj : ObjectId) (key : Hook) : Code State Unit :=
  (note obj .valueOf).bind fun _ =>
    match key with
    | .valueOf => .done ()
    | .toString => note obj .toString

def raise : Coerce State A :=
  .read fun h =>
    (heap.lift id (allocate .plain)).bind fun x =>
      .read fun t =>
        .write {t with exceptions := h.heap.next::t.exceptions} (.done (.error (.thrown x)))

def coerce : DataViewRange.Plan A → Coerce State A
  | .result reply => .done reply
  | .poison obj method => (invokeHook obj method).bind fun _ => raise

theorem coerces (arg : DataViewRange.Plan A) : Converts (coerce arg) arg.run := by
  intro h
  cases arg with
  | result => rfl
  | poison obj method => cases method <;> rfl

theorem poison {obj : ObjectId} {method : Hook} {reply : Except DataViews.Error A} :
    Trace (coerce (.poison obj method)) h reply k ↔
      reply = .error (.thrown (.object h.heap.next)) ∧ k = h.poison obj method := by
  rw [Trace,trace_iff,coerces,DataViewRange.Plan.run,Option.some.injEq,Prod.mk.injEq]
  exact and_congr eq_comm eq_comm

def access (slots : Slots) (op : Operation) (args : DataViewRange.Arguments) :
    Code State (Except Failure Access) :=
  ordered slots args.receiver op args.conversions (coerce args.index) (coerce args.value)

theorem access_eq (slots : Slots) (op : Operation) (args : DataViewRange.Arguments) (h : State) :
    effect (access slots op args) h = some (prepare slots args.receiver op args.conversions h) :=
  ordered_eq (op:=op) (input:=args.conversions) (coerces args.index) (coerces args.value) _ _ _

end JsProof.Test262.DataViewFlow
