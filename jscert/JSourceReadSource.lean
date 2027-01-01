import JSourceReadParse

/-! The original source, script mode, helper bit, and list of power
    operands are parameters of both judgments. No domain gate is added. -/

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

variable {src header body a' b effective : String} {ts : Lex.Tokens}
  {powers : List (Nat × Nat)} {strict : Bool}

def StringGet.Pass (cfg : Input) (cx : E .t_execution_ctx) (helpers : Bool)
    (powers : List (Nat × Nat)) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    StringExotic.parse ts = some p ∧ StringExotic.operands p = powers ∧
    StringGet.Verified cfg cx helpers p

theorem StringGet.source_iff (cfg : Input) (cx : E .t_execution_ctx)
    (lex : LexedWith (DataViewNumericScan.lexCut a' b) strict effective ts)
    (parsed : StringExotic.parse ts = some program) :
    StringGet.Verified cfg cx helpers program ↔ StringExotic.Verified helpers program := by
  rw [StringGet.verified,and_iff_left (StringGet.valid_source lex parsed)]

theorem StringGet.pass_iff (cfg : Input) (cx : E .t_execution_ctx) :
    StringGet.Pass cfg cx helpers powers strict effective ↔
    StringExotic.Pass helpers powers strict effective := by
  constructor
  · rintro ⟨a,b,ts,p,lex,parsed,powers,checked⟩
    exact ⟨a,b,ts,p,lex,parsed,powers,(StringGet.source_iff cfg cx lex parsed).mp checked⟩
  · rintro ⟨a,b,ts,p,lex,parsed,powers,checked⟩
    exact ⟨a,b,ts,p,lex,parsed,powers,(StringGet.source_iff cfg cx lex parsed).mpr checked⟩

theorem StringGet.pass_cut (cfg : Input) (cx : E .t_execution_ctx)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewNumericScan.lexCut a' b body = .ok ts)
    (parsed : StringExotic.parse ts = some program)
    (uses : StringExotic.operands program = powers)
    (ok : StringExotic.check helpers program = true) (strict : Bool) :
    StringGet.Pass cfg cx helpers powers strict (script strict src) :=
  (StringGet.pass_iff cfg cx).mpr
    (StringExotic.pass_cut bind comment tokens parsed uses ok strict)

theorem StringGet.program_iff (cfg : Input) (cx : E .t_execution_ctx)
    (tokens : DataViewNumericScan.lexCut a' b body = .ok ts)
    (parsed : StringExotic.parse ts = some program) :
    StringGet.Verified cfg cx helpers program ↔ StringExotic.check helpers program = true :=
  (StringGet.agrees cfg cx (StringGet.parsed (StringGet.lex_text tokens) parsed)).symm

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.source_iff
#print axioms JsProof.JSCert.Source.StringGet.pass_iff
#print axioms JsProof.JSCert.Source.StringGet.pass_cut
#print axioms JsProof.JSCert.Source.StringGet.program_iff
