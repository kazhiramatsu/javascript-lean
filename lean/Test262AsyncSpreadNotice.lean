import Test262AsyncSpreadRequest

/-!
The pinned compareArray helper compares lengths and SameValue entries. A failed assertion throws Test262Error, rejecting the observer's child. The subsequent reaction passes the rejection to $DONE. A fulfillment bypasses the catch callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncSpread
open Values (Datum)
open Async (Outcome)

def compare : List Datum → List Datum → Bool
  | [],[] => true
  | v :: rest,w :: tail => Harness.same v w && compare rest tail
  | _,_ => false

theorem compare_iff (xs ys : List Datum) : compare xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | cons _ _ => constructor <;> intro h <;> cases h
  | cons x xs ih =>
    cases ys with
    | nil => constructor <;> intro h <;> cases h
    | cons y ys => rw [compare,Bool.and_eq_true,Harness.same_iff,ih,List.cons.injEq]

def lookup : List Datum → Nat → Option Datum
  | [],_ => none
  | x :: _,0 => some x
  | _ :: rest,i+1 => lookup rest i

def test (scene : Scene) (item : Reply) (assertion : Test) : Option Bool := do
  if let .done expected := assertion then return item.done == expected
  let .reference id value := item.value | none
  match assertion,value with
  | .distinct,_ =>
    guard scene.arr.isSome
    return id != 0
  | .array,.array _ => return true
  | .array,_ => return false
  | .compare,.array xs => return compare xs (← scene.arr)
  | .length expected,.array xs => return xs.length == expected
  | .atIndex i expected,.array xs => return Harness.same ((lookup xs i).getD .undef) expected
  | .own k expected,.record obj => return Harness.same ((obj.get k).getD .undef) expected
  | .keys n,.record obj => return obj.order.length == n
  | _,_ => none

def checkAll (scene : Scene) (item : Reply) : List Test → Option Bool
  | [] => some true
  | head :: rest => do
    if ← test scene item head then checkAll scene item rest else return false

def checkReply (p : Program) (d : Data) (dest : Nat) (r : Outcome) : Transition := do
  let item ← delivered d r
  let ok ← checkAll p.scene item p.tests
  let result := if ok then Async.unitResult else .rejected (.testError 0)
  return ({d with tested := some ok},[.settle dest result])

def report (d : Data) (dest : Nat) (v : Async.Value) : Transition :=
  some ({d with signals := d.signals ++ [v]},[.settle dest Async.unitResult])

def catchOnly (d : Data) (dest : Nat) : Outcome → Transition
  | .rejected reason => report d dest reason
  | .fulfilled value => some (d,[.settle dest (.fulfilled value)])

def notify (d : Data) (dest : Nat) : Outcome → Transition
  | .rejected x | .fulfilled x => report d dest x

def dispatch (p : Program) (fresh : Nat) (d : Data) : Job → Transition
  | (.warm id,r) => complete fresh d id r
  | (.handoff dest,r) => handoff fresh d dest r
  | (.check dest,r) => checkReply p d dest r
  | (.recover dest,r) => catchOnly d dest r
  | (.done dest,r) => notify d dest r

end JsProof.Test262.AsyncSpread
