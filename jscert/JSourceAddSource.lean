import JSourceAddFrame

/-! Bind the whole successful setup and every ordered test to the
    same effective source. Retain the host power and helper inputs.
    The program receipt can refer directly to the parser's proposal. -/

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

variable {mode : Bool} {post : E .t_state}


variable {left right body : String} {ts : Lex.Tokens}

def StringAdd.Verified (cfg : Input) (cx : E .t_execution_ctx) (mode helpers : Bool)
    (program : StringExotic.Program) : Prop :=
  program.tests.any StringExotic.helper = helpers ∧ program.tests.isEmpty = false ∧
  ∃ st l, StringAdd.Frame cfg cx mode program.setup st l ∧
    BigIntMethod.Visits (StringGet.Test cfg st cx l program.setup) program.tests

theorem StringAdd.verified_iff :
    StringAdd.Verified cfg cx mode helpers program ↔
      StringDefine.Verified cfg cx mode helpers program := by
  simp only [StringAdd.Verified,StringAdd.frame_iff,StringDefine.Verified]

theorem StringAdd.program_iff (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool)
    (lex : DataViewNumericScan.lexCut left right body = .ok ts)
    (parsed : StringExotic.parse ts = some program) :
    StringAdd.Verified cfg cx mode helpers program ↔
      StringExotic.check helpers program = true :=
  StringAdd.verified_iff.trans (StringDefine.verified_iff.trans
    (StringGet.program_iff cfg cx lex parsed))

def StringAdd.Pass (cfg : Input) (cx : E .t_execution_ctx) (helpers : Bool)
    (powers : List (Nat × Nat)) (mode : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) mode effective ts ∧
    StringExotic.parse ts = some p ∧ StringExotic.operands p = powers ∧
    StringAdd.Verified cfg cx mode helpers p

theorem StringAdd.pass_iff {powers : List (Nat × Nat)} {effective : String}
    (cfg : Input) (cx : E .t_execution_ctx) :
    StringAdd.Pass cfg cx helpers powers mode effective ↔
      StringExotic.Pass helpers powers mode effective := by
  rw [← StringDefine.pass_iff cfg cx]
  simp only [StringAdd.Pass,StringDefine.Pass,StringAdd.verified_iff]

def StringAdd.Comparison (cfg : Input) (cx : E .t_execution_ctx) (mode helpers : Bool)
    (p : StringExotic.Program) : Prop :=
  StringAdd.Verified cfg cx mode helpers p ∧
    ∃ st l, ∃ f : StringAdd.Frame cfg cx mode p.setup st l,
      (∀ k x, p.setup.write = some (k,x) → StringAdd.Writes f k x) ∧
      ∀ (i : Nat) a, p.tests[i]? = some a → StringGet.Certified cfg st cx l p.setup a

theorem StringAdd.compare (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool)
    (lex : DataViewNumericScan.lexCut left right body = .ok ts)
    (parsed : StringExotic.parse ts = some program)
    (checked : StringExotic.check helpers program = true) :
    StringAdd.Comparison cfg cx mode helpers program := by
  have ok := (StringAdd.program_iff cfg cx mode lex parsed).mpr checked
  obtain ⟨s,ptr,f,every⟩ := StringDefine.at_index (StringAdd.verified_iff.mp ok)
  exact ⟨ok,s,ptr,StringAdd.frame_iff.mpr f,fun _ _ => StringAdd.assignment (StringAdd.frame_iff.mpr f),
    every⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAdd.verified_iff
#print axioms JsProof.JSCert.Source.StringAdd.program_iff
#print axioms JsProof.JSCert.Source.StringAdd.pass_iff
#print axioms JsProof.JSCert.Source.StringAdd.compare
