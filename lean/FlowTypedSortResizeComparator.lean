import Test262TypedSortResizeComparator
import FlowTypedSortGradedOrder
import FlowLinearQuery

/-! The ordinary sort uses numeric keys. The optional comparison
function instead converts both values to Number before checking parity,
including for BigInt elements. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSortResizeComposition
open Flow.Linear (Code machine effect fetch require insist isolate sequence)
open Flow (Runs)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Values (Number Datum)
open TypedArrayResize (format)
open GeneratorMeta (V num)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells atIndex concrete normalize)
open TypedSortResize
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {s t : Buffer} {r : Region} {b d : Block}
  {i n x : Nat} {v : V} {how : TypedSortResize.Order} {c : Context}
  {xs ys : List Nat} {caught twice : Bool}

open Flow.Linear.Query (eval)
open Compound.ArithmeticNumber (remainder)
open Objects.TypedArrays.NatSort (sign)
open ForOf.Resize (observed)

def parity (x : Number) : Code Unit Bool :=
  fetch (remainder x (.ofNat 2)) fun r =>
    if r.strictEqual (.ofNat 1) then .done true
    else insist (r.strictEqual (.ofNat 0)) (.done false)

theorem parity_eq (x : Number) : eval (parity x) = odd x := by
  rw [parity,Flow.Linear.Query.lookup,odd]
  apply Flow.Linear.continue_eq
  intro r
  cases r.strictEqual (.ofNat 1) <;> cases r.strictEqual (.ofNat 0) <;> rfl

def compare (how : TypedSortResize.Order) (big : Bool) : Flow.GradedSort.Compare := fun a b =>
  match how with
  | .oddFirst => fetch (observed a) fun x => fetch (observed b) fun y =>
    (parity x).bind fun m => (parity y).bind fun n => .done (choose m n (x.lt y) (y.lt x))
  | .standard => fetch (Objects.TypedArrays.Order.key big a) fun
    | .numeric x => fetch (Objects.TypedArrays.Order.key big b) fun
      | .numeric y => .done (sign x y)
      | _ => .blocked "non-numeric right key"
    | _ => .blocked "non-numeric left key"

theorem compare_eq (how : TypedSortResize.Order) (big : Bool) (a b : V) :
    eval (compare how big a b) = how.cmp big a b := by
  cases how with
  | oddFirst =>
    rw [compare,Flow.Linear.Query.lookup,Order.cmp]
    apply Flow.Linear.continue_eq
    intro x
    rw [Flow.Linear.Query.lookup]
    apply Flow.Linear.continue_eq
    intro y
    rw [Flow.Linear.Query.bind,parity_eq]
    apply Flow.Linear.continue_eq
    intro
    rw [Flow.Linear.Query.bind,parity_eq]
    exact Flow.Linear.continue_eq (fun _ => rfl)
  | standard =>
    rw [compare,Flow.Linear.Query.lookup,Order.cmp]
    apply Flow.Linear.continue_eq
    intro left
    cases left with
    | numeric =>
      dsimp only
      rw [Flow.Linear.Query.lookup]
      apply Flow.Linear.continue_eq
      intro right
      cases right <;> rfl
    | _ => rfl

theorem models (how : TypedSortResize.Order) (big : Bool) :
    Flow.GradedSort.Models (compare how big) (how.cmp big) := by
  intro x y z
  rw [← Flow.VM.execution_iff,Flow.Linear.Query.trace,compare_eq]

end JsProof.Test262.TypedSortResizeComposition
