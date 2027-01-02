import FlowTypedSortStableSource
import FlowTypedSortGradedOrder
import FlowLinearQuery

/-! Execute the callback's division and bitwise OR on both inputs.
The sign test observes the checked Number difference. A missing
intermediate result blocks the rest of this callback. -/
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

open Flow.Linear.Query (eval)
open Objects.ArraySearch (toLength truncate)
open Compound.ArithmeticNumber (run)
open Values (Number)
set_option exponentiation.threshold 4096

def bucketOf (x : Number) : Code Unit Number :=
  fetch (run x (.ofNat 4) .div) fun q =>
  fetch (run q (.ofNat 0) .bor) .done

theorem bucket_eq (x : Number) : eval (bucketOf x) = term x := by
  rw [bucketOf,Flow.Linear.Query.lookup,term]
  exact Flow.Linear.continue_eq (fun _ => Flow.Linear.Query.read _)

def differenceOf (x y : Number) : Code Unit Number :=
  (bucketOf x).bind fun u =>
  (bucketOf y).bind fun v =>
    let a := Int.ofNat (toLength (truncate u))
    let b := Int.ofNat (toLength (truncate v))
    Flow.Linear.insist (decide ((a-b).natAbs ≤ 2^53)) (.done (.ofInt (a-b)))

theorem difference_eq (x y : Number) : eval (differenceOf x y) = value x y := by
  rw [differenceOf,Flow.Linear.Query.bind,bucket_eq,value]
  apply Flow.Linear.continue_eq
  intro u
  rw [Flow.Linear.Query.bind,bucket_eq]
  apply Flow.Linear.continue_eq
  intro v
  rw [Flow.Linear.Query.test]
  rfl

def compare : Flow.GradedSort.Compare
  | .primitive (.number x),.primitive (.number y) =>
    (differenceOf x y).bind fun z => .done (result z)
  | _,_ => .blocked "unsupported comparison operands"

theorem compare_eq (x y : Objects.Value) : eval (compare x y) = cmp x y := by
  cases x with
  | primitive a =>
    cases a with
    | number a =>
      cases y with
      | primitive b =>
        cases b with
        | number b =>
          rw [compare,Flow.Linear.Query.bind,difference_eq,cmp]
          cases value a b <;> rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem comparator : Flow.GradedSort.Models compare cmp := by
  intro x y z
  rw [← Flow.VM.execution_iff,Flow.Linear.Query.trace,compare_eq]

end JsProof.Test262.TypedSortStableComposition
