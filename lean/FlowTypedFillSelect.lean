import FlowTypedFillUnits
import FlowLinearOptional
import Test262TypedArrayIndexSearch

/-!
The equal-byte refinement is valid for both ordinary named properties
and canonical numeric keys. It respects arbitrary prototype heaps,
lookup fuel and getter dispatch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedFill
open Objects TypedArrays DataViews Flow.Linear
open TypedArrayIndex (Snapshot Filled region converted)
open TypedArrayResize (format)
open DataViewFlow (Trace)
open ByteConversions (Column)
variable {s t u v : Bytes} {w : Witness} {le : Bool} {i : Nat} {col : Column}


open TypedArrayIndex (select)
variable {A : Type} {h : Heap A} {key : Key} {fuel : Nat}

theorem same_select (ok : Same s t) :
    select ⟨w,le,s⟩ h key fuel = select ⟨w,le,t⟩ h key fuel := by
  unfold select
  apply continue_eq
  intro route
  cases route with
  | ordinary => rfl
  | numeric n =>
    dsimp only
    rw [same_descriptor ok]

theorem same_has (ok : Same s t) :
    TypedArrayIndex.has ⟨w,le,s⟩ h key fuel = TypedArrayIndex.has ⟨w,le,t⟩ h key fuel := by
  rw [TypedArrayIndex.has,TypedArrayIndex.has,same_select ok]

theorem same_get (ok : Same s t) (call : Calls A) (receiver : Objects.Value) :
    TypedArrayIndex.fetch call ⟨w,le,s⟩ h key receiver fuel =
      TypedArrayIndex.fetch call ⟨w,le,t⟩ h key receiver fuel := by
  rw [TypedArrayIndex.fetch,TypedArrayIndex.fetch,same_select ok]

end JsProof.Test262.TypedFill
