import JModelIteratorConsumerBoundary
import JModelIteratorConsumerChecked

/-!
Translate the primitive data and getter observations separately from the stricter static slot reads in the executable checker.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorConsumerVM
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorApply (Env)
open IteratorInputs (userNext)
open IteratorPlan (hidden iterProto)
open IteratorConsumer (Mode Receiver plain mapper)
open Keyed.Constructor (nextKey valueKey)
variable {fn : ObjectId} {cls : Option ObjectId} {v : V} {recv : Receiver}
variable {out : Response}

def Reduced (cx : Context Cell) (recv : Receiver) (out : Response) :=
  IteratorApply.Read cx.hooks.call recv.heap recv.id (key "reduce") (.object Method.reduce.id) ∧
  (∃ k record h,
    Ends (IteratorGate.enter cx .fixed (required .reduce) mapper (.object recv.id))
      recv.heap (.normal (k,record)) h ∧
    Ends (IteratorApply.resume cx.hooks .reduce mapper none 4 (.normal (k,record))) h out.1 out.2) ∧
  (data out.2).invalid = false

theorem reduced_iff : Reduced cx recv out ↔ IteratorConsumer.Reduced cx recv out :=
  and_congr IteratorApply.read_iff (and_congr
    (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr IteratorGate.enter_iff IteratorApply.resume_iff) Iff.rfl)

def Consumed (cx : Context Cell) (recv : Receiver) (cls : Option ObjectId) (out : Response) :=
  match cls with
  | some _ => Reduced cx recv out
  | none => ∃ j t, IteratorApply.Begin cx .map recv.heap recv.id mapper j t ∧
      IteratorApply.Asked cx.hooks t j .next out

theorem consumed_iff : Consumed cx recv cls out ↔ IteratorConsumer.Consumed cx recv cls out := by
  cases cls with
  | some _ => exact reduced_iff
  | none =>
    exact exists_congr fun _ => exists_congr fun _ =>
      and_congr IteratorApply.begin_iff IteratorApply.asked_iff

theorem consumed (run : Ends (consume cx recv.id cls) recv.heap result t) :
    Consumed cx recv cls (result,t) :=
  consumed_iff.mpr (IteratorConsumer.consumed (consume_iff.mp run))

end JsProof.JSCert.Registered.IteratorConsumerVM
