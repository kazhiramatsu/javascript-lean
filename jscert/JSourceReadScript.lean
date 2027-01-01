import JSourceReadPaired
import JSourceStringModelTests

/-! An executable public interface for synthetic snippets.
    For a fixed source split, a failed parse cannot be counted as a
    failed semantic judgment on a different parse. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor sampleClass methodEntry)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m t : T}
  {v : Objects.Value} {str word : Text} {r : Getter}
  {out : E .t_out} {d : Option Descriptor}

open JsProof.Test262
open JsProof.Test262.StringExotic (Setup Assertion Subscript Program)
open JsProof.Test262.BoxedBrand (Receiver Family freshId World State)
variable {p : Setup} {a : Assertion} {x : Datum} {program : StringExotic.Program} {helpers : Bool}

variable {left right : String} {powers : List (Nat × Nat)}

def StringGet.parseCut (a b : String) : Option StringExotic.Program :=
  match DataViewNumericScan.lexCut a b (a ++ b) with
  | .ok ts => StringExotic.parse ts
  | .error _ => none

theorem StringGet.cut_iff (cfg : Input) (cx : E .t_execution_ctx) :
    ByteIndex.checkCut helpers powers left right = some true ↔
    ∃ program, StringGet.parseCut left right = some program ∧
      StringExotic.operands program = powers ∧ StringGet.Verified cfg cx helpers program := by
  rw [ByteIndex.checkCut]
  unfold StringGet.parseCut
  cases lex : DataViewNumericScan.lexCut left right (left ++ right) with
  | error => simp
  | ok ts =>
    simp only
    cases parsed : StringExotic.parse ts with
    | none => simp
    | some input =>
      simp only [Option.some.injEq,Bool.and_eq_true,decide_eq_true_iff,exists_eq_left']
      rw [StringGet.program_iff cfg cx lex parsed]

theorem StringGet.from_cut (cfg : Input) (cx : E .t_execution_ctx)
    (ok : ByteIndex.checkCut helpers powers left right = some true) :
    ∀ mode, StringGet.Pass cfg cx helpers powers mode (script mode (left ++ right)) :=
  fun mode => (StringGet.pass_iff cfg cx).mpr
    ((ByteIndex.certificate_iff helpers powers _).mpr (ByteIndex.from_cut _ _ ok) mode)

theorem StringGet.parsed_iff (cfg : Input) (cx : E .t_execution_ctx)
    (parsed : StringGet.parseCut left right = some program)
    (uses : StringExotic.operands program = powers) :
    ByteIndex.checkCut helpers powers left right = some true ↔
      StringGet.Verified cfg cx helpers program := by
  rw [StringGet.cut_iff cfg cx,parsed]
  simp only [Option.some.injEq,exists_eq_left',uses,true_and]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.cut_iff
#print axioms JsProof.JSCert.Source.StringGet.from_cut
#print axioms JsProof.JSCert.Source.StringGet.parsed_iff
