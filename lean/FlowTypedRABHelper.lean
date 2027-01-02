import Test262IteratorLocateProbe
import FlowTypedRABCell
import FlowLinearQuery

/-! The MayNeedBigInt helper tests the receiver's prototype chain.
A signed match skips the unsigned constructor lookup. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAccess
open Flow.Linear (Code machine effect fetch require insist isolate sequence)
open Flow (Runs)
open Objects (ObjectId Key)
open Objects.Assign (indexKey lengthKey)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Values (Datum)
open TypedArrayResize (format)
open GeneratorMeta (V num)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells atIndex concrete normalize)
open IteratorResizeEdit (Memory memory fromValue base)
open ForOf.Resize (scalar conversion load)
variable {e : Element} {le big : Bool} {s t : Buffer} {r : Region} {b d : Block}
  {i n x : Nat} {v : V}

open Flow.Linear.Query (eval)
open GeneratorMeta (World)
open IteratorResizeCallback (shape)

def test (h : World) (name : String) : Code Unit Bool :=
  fetch (h.read name) fun
  | .object i => fetch (h.instanceTest (.object 7) i) .done
  | _ => .blocked "constructor expected"

def convert (e : Element) (derived : Bool) (n : Nat) : Code Unit V :=
  let h := shape e derived
  (test h "BigInt64Array").bind fun signed =>
    if signed then .done (emitted true n)
    else (test h "BigUint64Array").bind fun unsigned => .done (emitted unsigned n)

theorem convert_eq (e : Element) (derived : Bool) (n : Nat) :
    eval (convert e derived n) = IteratorLocate.helper e derived n := by
  let h := shape e derived
  have a : h.read "BigInt64Array" = some (.object 4) := rfl
  have b : h.read "BigUint64Array" = some (.object 5) := rfl
  unfold convert IteratorLocate.helper
  dsimp only
  rw [Flow.Linear.Query.bind,test,Flow.Linear.Query.lookup,show (shape e derived).read
    "BigInt64Array" = _ from a]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.Query.read]
  apply Flow.Linear.continue_eq
  intro signed
  cases signed with
  | true => rfl
  | false =>
    rw [ite_eq_right (by decide : ¬ false = true),ite_eq_right (by decide : ¬ false = true)]
    rw [Flow.Linear.Query.bind,test,Flow.Linear.Query.lookup,show (shape e derived).read
      "BigUint64Array" = _ from b]
    dsimp only [Bind.bind,Option.bind]
    rw [Flow.Linear.Query.read]
    exact Flow.Linear.continue_eq (fun _ => rfl)

theorem convert_iff {derived : Bool} : DataViewFlow.Trace (convert e derived n) () v () ↔
    IteratorLocate.helper e derived n = some v := by
  rw [DataViewFlow.Trace,Flow.Linear.Query.trace,convert_eq]

end JsProof.Test262.ResizeAccess
