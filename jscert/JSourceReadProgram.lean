import JSourceReadEntry

/-! A whole-program judgment for the exact AST of the string profile.
    Every assertion is made on the single post-setup state. -/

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

def StringGet.Verified (cfg : Input) (cx : E .t_execution_ctx)
    (helpers : Bool) (program : StringExotic.Program) : Prop :=
  program.tests.any StringExotic.helper = helpers ∧ program.tests.isEmpty = false ∧
  ∃ st l, ∃ frame : StringGet.Frame cfg cx program.setup st l,
    (Typed.Derives cfg (StringGet.entry program.setup frame.made.valid cx) ∧
      Execution.Derives cfg (StringGet.entry program.setup frame.made.valid cx)) ∧
    BigIntMethod.Visits (StringGet.Test cfg st cx l program.setup) program.tests

theorem StringGet.tested (frame : StringGet.Frame cfg cx p st l) (tests : List Assertion) :
    BigIntMethod.Visits (StringGet.Test cfg st cx l p) tests ↔
      BigIntMethod.Visits (Assertion.Observed p) tests := by
  have same : StringGet.Test cfg st cx l p = Assertion.Observed p :=
    funext fun _ => propext (StringGet.observation_iff frame)
  rw [same]

theorem StringGet.verified (cfg : Input) (cx : E .t_execution_ctx) :
    StringGet.Verified cfg cx helpers program ↔
      StringExotic.Verified helpers program ∧ StringGet.ValidWrite program.setup := by
  constructor
  · rintro ⟨inc,present,st,l,frame,_,tested⟩
    exact ⟨⟨inc,present,frame.made,frame.stored,(StringGet.tested frame _).mp tested⟩,frame.valid⟩
  · rintro ⟨ok,safe⟩
    have ready := StringGet.ready_iff.mpr ⟨ok.createdObject,ok.initialized⟩
    obtain ⟨st,l,frame⟩ := (StringGet.frame_iff cfg cx).mpr ⟨ready,safe⟩
    exact ⟨ok.includeMatched,ok.present,st,l,frame,StringGet.invoked cfg cx frame.made.valid,
      (StringGet.tested frame _).mpr ok.tested⟩

def StringGet.writeOK (p : Setup) :=
  match p.write with
  | none => true
  | some (word,_) => StringReplay.valid word

theorem StringGet.write_iff : StringGet.writeOK p = true ↔ StringGet.ValidWrite p := by
  rw [StringGet.writeOK,StringGet.ValidWrite]
  cases p.write with
  | none => simp
  | some pair => cases pair; simp [StringReplay.valid_iff]

def StringGet.check (helpers : Bool) (program : StringExotic.Program) :=
  StringExotic.check helpers program && StringGet.writeOK program.setup

theorem StringGet.check_iff (cfg : Input) (cx : E .t_execution_ctx) :
    StringGet.check helpers program = true ↔ StringGet.Verified cfg cx helpers program := by
  rw [StringGet.check,Bool.and_eq_true,StringGet.write_iff,StringGet.verified,
    StringGet.verified_iff]

theorem StringGet.agrees (cfg : Input) (cx : E .t_execution_ctx)
    (valid : StringGet.ValidWrite program.setup) :
    StringExotic.check helpers program = true ↔ StringGet.Verified cfg cx helpers program := by
  rw [StringGet.verified,StringGet.verified_iff,and_iff_left valid]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.tested
#print axioms JsProof.JSCert.Source.StringGet.verified
#print axioms JsProof.JSCert.Source.StringGet.write_iff
#print axioms JsProof.JSCert.Source.StringGet.check_iff
#print axioms JsProof.JSCert.Source.StringGet.agrees
