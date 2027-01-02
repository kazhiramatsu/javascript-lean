import FlowTypedSortStableSource

/-! Exchange endpoints, then operate on the interior. A step with an
empty or singleton interval leaves that interval as it stands. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortStableComposition
open Flow.Linear (Code effect machine fetch sequence require)
open Flow (Runs)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedSortStable
open TypedSortStable.SourceArray (ascending descending)
open DataViewFlow (Trace)
variable {n : Nat} {xs ys : List Nat} {e : Element} {f : Factory} {le : Bool}

open TypedSortStable.SourceArray (Swaps mirrored)

def exchange : Nat → List Nat → Code Unit (List Nat)
  | 0,_ => .blocked "insufficient swap budget"
  | _+1,[] => .done []
  | fuel+1,x::tail =>
    .read fun _ => match tail.reverse with
    | [] => .done [x]
    | y::rest => (exchange fuel rest.reverse).bind fun middle => .done (y::(middle ++ [x]))

theorem exchanged {fuel : Nat} (swaps : Swaps xs ys) (enough : xs.length < fuel) :
    effect (exchange fuel xs) () = some (ys,()) := by
  induction swaps generalizing fuel with
  | empty => cases fuel with
    | zero => cases enough
    | succ => rfl
  | center => cases fuel with
    | zero => cases enough
    | succ => rfl
  | @swap inner result x y pass ih =>
    cases fuel with
    | zero => cases enough
    | succ fuel =>
      have small := Nat.lt_of_succ_lt_succ enough
      rw [List.length_append] at small
      rw [exchange,effect,List.reverse_append]
      change effect ((exchange fuel inner.reverse.reverse).bind fun middle =>
        .done (y::(middle ++ [x]))) () = _
      rw [List.reverse_reverse,sequence,ih (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) small)]
      rfl

theorem exchange_iff :
    Trace (exchange (xs.length+1) xs) () ys () ↔ Swaps xs ys := by
  rw [Trace,Flow.Linear.trace_iff]
  constructor
  · intro run
    have ok := mirrored xs
    rw [exchanged ok (Nat.lt_succ_self _)] at run
    cases run
    exact ok
  · exact fun h => exchanged h (Nat.lt_succ_self _)

end JsProof.Test262.TypedSortStableComposition
