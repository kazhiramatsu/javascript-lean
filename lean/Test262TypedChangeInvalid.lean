import Test262TypedChangeInvalidTable
import Test262TypedChangeInvalidDetach

/-!
Keep script membership tied to the expected helper list. Each
accepted body covers the whole receiver record, and a detached section
only when the model includes the host detach hook.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeInvalid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Capacity)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout target firstId secondId)
open TypedArraySetup (Request)
open KeyedTable.Read (Reader take text datum)
open Assignments (ascii)
open TypedCallback.Read (family binding nat)

def verify (withDetach : Bool) (p : Program) :=
  decide (p.op.follows = withDetach) && (!p.rows.isEmpty && checked p.rows) &&
  (!withDetach || (Family.numeric.elements true).all p.request.ok)

structure Passed (withDetach : Bool) (p : Program) : Prop where
  body : p.op.follows = withDetach
  nonempty : p.rows ≠ []
  tested : Loop p.op (record {} p.rows)
  extra : withDetach = true → DetachLoop p

theorem verified {withDetach : Bool} {p : Program} (ok : verify withDetach p = true) :
    Passed withDetach p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
  obtain ⟨⟨body,notEmpty,items⟩,extra⟩ := ok
  refine ⟨body,?_,enumerated _ items,?_⟩
  · intro no
    rw [no] at notEmpty
    cases notEmpty
  · intro on
    rw [on,Bool.not_true,Bool.false_or] at extra
    exact detachLoop extra

def Pass (withDetach strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed withDetach p

theorem passBoth {withDetach : Bool} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (result : verify withDetach p = true) (mode : Bool) :
    Pass withDetach mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified result⟩
end JsProof.Test262.TypedChangeInvalid
