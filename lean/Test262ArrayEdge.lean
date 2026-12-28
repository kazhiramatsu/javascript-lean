import Test262ArrayEdgeCatch

/-!
Scripts are bound to their actual helper requirements. The two
forms share the arithmetic and ordinary object operations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEdge
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open ArrayCallback (Event Executes)
open ArraySearch (limit)
open Compound.ArithmeticNumber (sum)

def succeeded : Program → Bool
  | .edit e => e.run.isSome
  | .collect f => f.run.isSome

def Completed : Program → Prop
  | .edit e => ∃ t, e.Complete t
  | .collect f => ∃ tr, f.Complete tr

def verify (helper : Bool) (p : Program) := decide (helper = p.helper) && succeeded p
def Passed (helper : Bool) (p : Program) := helper = p.helper ∧ Completed p

variable {p : Program} {helper : Bool}

theorem accepted {A : Type} {x : Option A} {complete : A → Prop}
    (ok : ∀ {y}, x = some y ↔ complete y) :
    x.isSome = true ↔ ∃ y, complete y := by
  constructor
  · intro yes
    cases hit : x with
    | none => rw [hit] at yes;cases yes
    | some y => exact ⟨y,ok.mp hit⟩
  · rintro ⟨_,done⟩
    rw [ok.mpr done]
    rfl

theorem verify_iff : verify helper p = true ↔ Passed helper p := by
  rw [verify,Passed,Bool.and_eq_true,decide_eq_true_iff]
  apply and_congr_right_iff.mpr
  intro _
  cases p with
  | edit => exact accepted edit_iff
  | collect => exact accepted fold_iff

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helper p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify helper p = true) (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verify_iff.mp checked⟩
end JsProof.Test262.ArrayEdge
