import JModelIteratorConsumerBuild

/-!
A failed reduction must enter successfully before the consuming step. A lazy mapper must allocate its helper before a next request can raise TypeError.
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
def reduce (cx : Context Cell) (i : ObjectId) : Code Memory (Objects.Completion V) :=
  .read fun h => insist (IteratorInputs.intrinsicAt h i .reduce) <|
    (IteratorGate.enter cx .fixed (required .reduce) mapper (.object i)).bind fun
      | .normal (k,r) =>
        (IteratorApply.resume cx.hooks .reduce mapper none 4 (.normal (k,r))).bind fun z =>
          .read fun t => insist (!(data t).invalid) (.done z)
      | _ => .blocked "reduction failed before iteration"

theorem reduce_eq (cx : Context Cell) (recv : Receiver) :
    effect (reduce cx recv.id) recv.heap = IteratorConsumer.reduce cx recv := by
  rw [reduce,effect,Flow.Linear.test,IteratorConsumer.reduce]
  apply continue_eq
  rintro ⟨⟩
  rw [sequence,IteratorGate.enter_eq]
  apply continue_eq
  rintro ⟨exit,t⟩
  cases exit with
  | normal pair =>
    obtain ⟨k,r⟩ := pair
    dsimp only
    rw [sequence,IteratorApply.resume_eq]
    apply continue_eq
    rintro ⟨e,z⟩
    rw [effect,Flow.Linear.test]
    rfl
  | _ => rfl

def consume (cx : Context Cell) (i : ObjectId) :
    Option ObjectId → Code Memory (Objects.Completion V)
  | some _ => reduce cx i
  | none => (IteratorApply.beginHelper cx .map i mapper).bind fun j =>
    IteratorApply.ask cx.hooks j .next

theorem consume_eq (cx : Context Cell) (recv : Receiver) (cls : Option ObjectId) :
    effect (consume cx recv.id cls) recv.heap = IteratorConsumer.consume cx recv cls := by
  cases cls with
  | some _ => exact reduce_eq cx recv
  | none =>
    rw [consume,sequence,IteratorApply.begin_eq,IteratorConsumer.consume]
    apply continue_eq
    rintro ⟨j,t⟩
    exact IteratorApply.ask_eq cx.hooks j .next t []

theorem consume_iff :
    Ends (consume cx recv.id cls) recv.heap result t ↔
      IteratorConsumer.consume cx recv cls = some (result,t) := by
  rw [relation,Flow.Linear.runs_iff,consume_eq]

end JsProof.JSCert.Registered.IteratorConsumerVM
