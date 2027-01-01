import JSourceReadSetup

/-! Instantiate the String constructor with the actual object allocated
    by primitive boxing. Explicit construction also converts its input
    to text before allocating. -/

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
variable {p : Setup} {a : Assertion} {x : Datum} {program : Program} {helpers : Bool}

open Erasure

def StringGet.construct (valid : Text.Valid str) (cx : E .t_execution_ctx) : Judgment :=
  .expr F.state_initial_0 cx
    (F.spec_construct_string_1_1 (ByteIndex.asString str valid)) (StringBox.reply valid)

theorem StringGet.convert_text (valid : Text.Valid str) :
    (ByteIndex.asString str valid) = F.convert_prim_to_string_1 (ByteIndex.asString str valid) := by
  have text : Payload (units str) := payload_literal (.text _)
  apply Subtype.ext
  change units str = op {} "convert_prim_to_string" [op {} "prim_string" [units str]]
  rw [text.prim_string]
  exact (compute_eq r153 (single_ok text.1) rfl).symm

theorem StringGet.slots (valid : Text.Valid str) :
    let obj := StringBox.create valid
    F.object_proto__1 obj = F.prealloc_string_proto_0 ∧ F.object_class__1 obj = F.lit13 ∧
    F.object_extensible__1 obj = F.true_0 ∧
    F.object_prim_value__1 obj = F.Some_1 (show E .t_value from ByteIndex.asString str valid) ∧
    F.object_get_own_prop__1 obj = F.builtin_get_own_prop_string_0 := by
  intro obj
  have ptr : (loc 70).ok = true := by simp [loc,T.ok]
  have safe := single_ok (StringBox.safe str)
  have text : Payload (units str) := payload_literal (.text _)
  refine ⟨Subtype.ext ?_,Subtype.ext ?_,Subtype.ext ?_,Subtype.ext ?_,Subtype.ext ?_⟩
  · change op {} "object_proto_" [(StringBox.create valid).val] = op {} "value_object" [F.prealloc_string_proto_0.val]
    rw [StringBox.content,StringBox.prototype.1,compute_eq (v := loc 70) r1015 (single_ok ptr) rfl]
    exact compute_eq r358 safe rfl
  · change op {} "object_class_" [(StringBox.create valid).val] = _
    rw [StringBox.content,StringBox.prototype.2.1]
    exact compute_eq r331 safe rfl
  · change op {} "object_extensible_" [(StringBox.create valid).val] = op {} "true" []
    rw [StringBox.content,compute_eq (xs := []) (v := yes) r996 rfl rfl]
    exact compute_eq r338 safe rfl
  · change op {} "object_prim_value_" [(StringBox.create valid).val] =
      op {} "Some" [op {} "value_prim" [op {} "prim_string" [units str]]]
    rw [StringBox.content,text.prim_string,text.value_prim,node_eq r70 (single_ok text.1)]
    exact compute_eq r353 safe rfl
  · change op {} "object_get_own_prop_" [(StringBox.create valid).val] =
      op {} "builtin_get_own_prop_string" []
    rw [StringBox.content,node_eq (xs := []) r133 rfl]
    exact compute_eq r344 safe rfl

theorem StringGet.new_string (cfg : Input) (cx : E .t_execution_ctx) (valid : Text.Valid str) :
    Typed.Derives cfg (StringGet.construct valid cx) ∧
    Execution.Derives cfg (StringGet.construct valid cx) := by
  obtain ⟨proto,cls,ext,box,getter⟩ := StringGet.slots valid
  let s := ByteIndex.asString str valid
  let base := F.state_initial_0
  let prior := StringBox.intermediate valid
  let final := StringBox.final valid
  let recv := StringBox.pointer valid
  let obj := StringBox.create valid
  have link := StringBox.link valid
  have install := (StringBox.installs valid final).mpr rfl
  exact ⟨Typed.Derives.red_spec_construct_string_1 base cx _ _ _
    (Typed.Derives.red_spec_to_string_prim base cx s s (StringGet.convert_text valid))
    (Typed.Derives.red_spec_construct_string_2 base base prior final cx recv s obj
      proto cls ext box getter link install),
    Execution.Derives.red_spec_construct_string_1 base cx _ _ _
    (Execution.Derives.red_spec_to_string_prim base cx s s (StringGet.convert_text valid))
    (Execution.Derives.red_spec_construct_string_2 base base prior final cx recv s obj
      proto cls ext box getter link install rfl)⟩

def StringGet.start (p : Setup) (valid : Text.Valid p.text) (cx : E .t_execution_ctx) :=
  if p.construct then StringGet.construct valid cx else StringBox.coerce valid cx

theorem StringGet.starts (cfg : Input) (cx : E .t_execution_ctx) (valid : Text.Valid p.text) :
    Typed.Derives cfg (StringGet.start p valid cx) ∧ Execution.Derives cfg (StringGet.start p valid cx) := by
  rw [StringGet.start]
  split
  · exact StringGet.new_string cfg cx valid
  · exact StringBox.converted cfg cx valid

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.convert_text
#print axioms JsProof.JSCert.Source.StringGet.slots
#print axioms JsProof.JSCert.Source.StringGet.new_string
#print axioms JsProof.JSCert.Source.StringGet.starts
