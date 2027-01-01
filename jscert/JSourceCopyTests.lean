import JSourceCopyFile
import Test262Reflexivity

/-! Standalone controls, independent of the upstream scripts. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false
set_option exponentiation.threshold 4096

namespace JsProof.JSCert.Source
open Objects Values
open JsProof.Test262
open Objects.TypedArrays.Transfer
open TypedSetPrimitive (Task Memory)
open TypedArrayFamily (Family)
open TypedArrayStates (targetId)
open ArraySearch (truncate toLength)
open Assign (lengthKey indexKey)

open TypedSetPrimitive (ops)
variable {k : Family} {a : Task} {str : Text} {d : StringCopy.Plan}
  {z h t : Memory} {o : Object} {i index len : Nat}

open TypedSetPrimitive (OutcomeOf Executes)
variable {cfg : Concrete.Input} {cx : Typed.E .t_execution_ctx}
  {start : Nat} {seen : Text} {xs : ByteConversions.Column}

def StringCopy.probe (big : Bool) : Task :=
  let cell := fun (n : Nat) => if big then Datum.big n else Datum.number (.ofNat n)
  ⟨[cell 0, cell 0, cell 0, cell 0], .primitive (.text [50,52]),
    .primitive (.number (.ofNat 1)), .cells [cell 0, cell 2, cell 4, cell 0]⟩

def StringCopy.demo (big : Bool) : TypedSetPrimitive.Program :=
  ⟨if big then .big else .numeric,[StringCopy.probe big]⟩

theorem StringCopy.checked (big : Bool) :
    TypedSetPrimitive.verify (StringCopy.demo big) = true := by
  cases big <;> kernel_rfl

theorem StringCopy.example_log (big : Bool) :
    StringCopy.logs (StringCopy.demo big) = [[50,52]] :=
  StringCopy.recorded (StringCopy.checked big)

theorem StringCopy.example_receipt (big : Bool) (cfg : Concrete.Input)
    (cx : Typed.E .t_execution_ctx) :
    ∃ d o start z xs, StringCopy.Receipt cfg cx (StringCopy.demo big).k
      (StringCopy.probe big) [50,52] [50,52] d o start z xs := by
  exact StringCopy.receipt cfg cx rfl
    ⟨by change 4 ≤ 10; decide, .inr ⟨_,rfl⟩⟩
    ((TypedSetPrimitive.verified (StringCopy.checked big)).2.2 _ (.head _))

theorem StringCopy.no_stale (big : Bool) :
    ¬ Executes (StringCopy.demo big).k (StringCopy.probe big)
      (.cells (StringCopy.probe big).before) := by
  intro stale
  have unique := stale.unique
    ((TypedSetPrimitive.verified (StringCopy.checked big)).2.2 _ (.head _))
  cases big <;> cases unique

theorem StringCopy.no_swap (big : Bool) :
    ¬ StringCopy.Rows cfg cx (StringCopy.demo big).k [StringCopy.probe big] [[52,50]] := by
  intro reversed
  cases reversed.identify

theorem StringCopy.no_skip (big : Bool) :
    ¬ StringCopy.Rows cfg cx (StringCopy.demo big).k [StringCopy.probe big] [] := by
  intro omitted
  cases omitted.identify

theorem StringCopy.empty_differs (a : Task) :
    StringCopy.strings [{a with source:=.primitive (.text [])}] = [[]] ∧
    StringCopy.strings [{a with source:=.primitive (.flag false)}] = [] :=
  ⟨rfl,rfl⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringCopy.checked
#print axioms JsProof.JSCert.Source.StringCopy.example_log
#print axioms JsProof.JSCert.Source.StringCopy.example_receipt
#print axioms JsProof.JSCert.Source.StringCopy.no_stale
#print axioms JsProof.JSCert.Source.StringCopy.no_swap
#print axioms JsProof.JSCert.Source.StringCopy.no_skip
#print axioms JsProof.JSCert.Source.StringCopy.empty_differs
