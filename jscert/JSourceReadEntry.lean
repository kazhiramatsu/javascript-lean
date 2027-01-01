import JSourceReadLine

/-! Distinguish the two preallocated built-in invocations in the source
    reader. A plain call returns the primitive, so its later read boxes
    that same primitive. The constructor returns the allocated object. -/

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

open Erasure

def StringGet.args (valid : Text.Valid str) : E (.seq .t_value) :=
  F.sym47 (show E .t_value from ByteIndex.asString str valid) F.nil_0

theorem StringGet.arguments (valid : Text.Valid str) :
    StringGet.args valid ≠ F.nil_0 ∧
      holds (F.arguments_from_2 (StringGet.args valid) (StringGet.args valid)) := by
  have text : Payload (units str) := payload_literal (.text _)
  have nil : (@F.nil_0 .t_value).val = nilV :=
    compute_eq (k := "nil") (xs := []) r321 rfl rfl
  have arg : (StringGet.args valid).val = ls [units str] := by
    change op {} "::" [op {} "value_prim" [op {} "prim_string" [units str]],(@F.nil_0 .t_value).val] = _
    rw [text.prim_string,text.value_prim,nil]
    exact compute_eq r47 (both_ok text.1 (by simp [nilV,atom,T.ok])) rfl
  refine ⟨fun eq => ?_,?_⟩
  · have clash := arg.symm.trans ((congrArg Subtype.val eq).trans nil)
    cases clash
  · change op {} "arguments_from" [(StringGet.args valid).val,(StringGet.args valid).val] = yes
    rw [arg]
    have clean : (ls [units str]).ok = true := by simp [ls,T.ok,units]
    apply compute_eq r85 (both_ok clean clean)
    change some (flag ((units str == units str) && true)) = _
    rw [(T.beq_iff _ _).mpr rfl]
    rfl

def StringGet.entry (p : Setup) (valid : Text.Valid p.text) (cx : E .t_execution_ctx) :=
  if p.construct then
    Judgment.expr F.state_initial_0 cx
      (F.spec_construct_prealloc_2 F.prealloc_string_0 (StringGet.args valid))
      (StringBox.reply valid)
  else
    Judgment.expr F.state_initial_0 cx
      (F.spec_call_prealloc_3 F.prealloc_string_0 F.undef_0 (StringGet.args valid))
      (F.out_ter_2 F.state_initial_0 (ByteIndex.asString p.text valid))

theorem StringGet.invoked (cfg : Input) (cx : E .t_execution_ctx) (valid : Text.Valid p.text) :
    Typed.Derives cfg (StringGet.entry p valid cx) ∧ Execution.Derives cfg (StringGet.entry p valid cx) := by
  let s := ByteIndex.asString p.text valid
  let base := F.state_initial_0
  have first := StringGet.arguments valid
  rw [StringGet.entry]
  split
  · have constructor := StringGet.new_string cfg cx valid
    exact ⟨Typed.Derives.red_spec_construct_string_non_empty base cx _ _ _
      first.1 first.2 constructor.1,Execution.Derives.red_spec_construct_string_non_empty base cx _ _ _
      first.1 first.2 constructor.2⟩
  · exact ⟨Typed.Derives.red_spec_call_string_non_empty base cx _ _ _ _ _ first.2
      (Typed.Derives.red_spec_to_string_prim base cx s s (StringGet.convert_text valid))
      (Typed.Derives.red_spec_call_string_non_empty_1 base base cx s),
    Execution.Derives.red_spec_call_string_non_empty base cx _ _ _ _ _ first.2
      (Execution.Derives.red_spec_to_string_prim base cx s s (StringGet.convert_text valid))
      (Execution.Derives.red_spec_call_string_non_empty_1 base base cx s)⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.arguments
#print axioms JsProof.JSCert.Source.StringGet.invoked
