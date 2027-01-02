import JSourceCreationHeap

/-! Full descriptors in the strict branch of §13.2. Length comes from
the formal parameter list, not the actuals supplied to a future call.
The two references have different configurability. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Creation

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit bit_out atom_clean text_clean arguments spelling)
open WithStmt (pointer pointer_clean)
open Objects (Object Descriptor)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post next final : St} {cx : Ctx}
  {scope : Local.Path} {fn : E .t_object_loc} {recvArg : E .t_value} {source : E .t_string}
  {vs : List Flow.Val} {cmds : List Param.Command} {n i : Nat}
  {e : Expression} {out : E .t_out} {s t x y k m label : T}
  {o : Object} {d : Descriptor} {w : Values.Text}

def constructorKey : Values.Text := [99,111,110,115,116,114,117,99,116,111,114]
def prototypeKey : Values.Text := [112,114,111,116,111,116,121,112,101]

theorem constructor_ok : Values.Text.Valid constructorKey := by
  intro v mem
  simp [constructorKey] at mem
  omega

theorem prototype_ok : Values.Text.Valid prototypeKey := by
  intro v mem
  simp [prototypeKey] at mem
  omega

theorem arguments_ok : Values.Text.Valid arguments := by
  intro v mem
  simp [arguments] at mem
  omega

theorem constructor_word : F.lit23.val = units constructorKey := by
  change op {} "\"constructor\"" [] = _
  unfold op
  rfl

theorem prototype_word : F.lit30.val = units prototypeKey := by
  change op {} "\"prototype\"" [] = _
  unfold op
  rfl

def arity : Descriptor := .data (.primitive (.number (Values.Number.ofNat 1))) false false false
def link (n : Nat) (configurable : Bool) : Descriptor :=
  .data (.object (n + 65536)) true false configurable

def measure : E .t_attributes :=
  F.attributes_data_intro_4 (F.JsNumber_of_int_1 (F.length_1 ArgObject.formal))
    F.false_0 F.false_0 F.false_0

def back (n : Nat) : E .t_attributes :=
  F.attributes_data_intro_4 (F.value_object_1 (pointer n)) F.true_0 F.false_0 F.true_0

def forward (n : Nat) : E .t_attributes :=
  F.attributes_data_intro_4 (F.value_object_1 (pointer n)) F.true_0 F.false_0 F.false_0

theorem measure_eq : measure = Field.attr arity := by
  have raw : (F.length_1 ArgObject.formal).val = .z 1 := by
    change op {} "length" [ArgObject.formal.val] = _
    rw [ArgObject.formal_eq]
    exact compute_eq r305 (single_ok Binding.names_ok) rfl
  have value : (F.JsNumber_of_int_1 (F.length_1 ArgObject.formal)).val =
      num (Values.Number.ofNat 1) := by
    change op {} "JsNumber.of_int" [(F.length_1 ArgObject.formal).val] = _
    rw [raw]
    exact compute_eq r62 (single_ok (by simp [T.ok])) rfl
  have p : Erasure.Payload (num (Values.Number.ofNat 1)) := Erasure.payload_literal (.number _)
  apply Subtype.ext
  rw [Field.attr_val]
  change op {} "attributes_data_of" [op {} "attributes_data_intro"
    [op {} "value_prim" [op {} "prim_number"
      [(F.JsNumber_of_int_1 (F.length_1 ArgObject.formal)).val]],F.false_0.val,
        F.false_0.val,F.false_0.val]] = _
  rw [value,p.prim_number,p.value_prim,false_bit,
    compute_eq (v := .attr arity) r97
      (Catch.four_ok p.1 Binding.no_ok Binding.no_ok Binding.no_ok) rfl]
  exact compute_eq r100 (single_ok (by simp [T.ok])) rfl

theorem link_eq (n : Nat) {config : E .t_bool} {b : Bool} (eq : config.val = flag b) :
    F.attributes_data_of_1 (F.attributes_data_intro_4 (F.value_object_1 (pointer n))
      F.true_0 F.false_0 config) = Field.attr (link n b) := by
  apply Subtype.ext
  rw [Field.attr_val]
  change op {} "attributes_data_of" [op {} "attributes_data_intro"
    [(WithStmt.boxed n).val,F.true_0.val,F.false_0.val,config.val]] = _
  rw [WithStmt.boxed_value,true_bit,false_bit,eq,
    compute_eq (v := .attr (link n b)) r97
      (Catch.four_ok (pointer_clean n) yes_clean Binding.no_ok (Branch.boolean_clean _)) (by cases b <;> rfl)]
  exact compute_eq r100 (single_ok (by simp [T.ok])) rfl

theorem arity_request (n : Nat) :
    (F.spec_object_define_own_prop_4 (pointer n) F.lit27 measure F.false_0).val =
      ArgObject.define n StringBox.name arity := by
  apply ArgObject.request rfl (congrArg Subtype.val StringBox.literal)
  rw [measure_eq]
  exact Field.as_full _

theorem back_request (n i : Nat) :
    (F.spec_object_define_own_prop_4 (pointer i) F.lit23 (back n) F.false_0).val =
      ArgObject.define i constructorKey (link n true) := by
  apply ArgObject.request rfl constructor_word
  rw [show back n = Field.attr (link n true) from link_eq n true_bit]
  exact Field.as_full _

theorem forward_request (n i : Nat) :
    (F.spec_object_define_own_prop_4 (pointer n) F.lit30 (forward i) F.false_0).val =
      ArgObject.define n prototypeKey (link i false) := by
  apply ArgObject.request rfl prototype_word
  rw [show forward i = Field.attr (link i false) from link_eq i false_bit]
  exact Field.as_full _

theorem caller_request (n : Nat) :
    (F.spec_object_define_own_prop_4 (pointer n) F.lit21 ArgObject.denied F.false_0).val =
      ArgObject.define n ArgObject.caller Accessor.restricted :=
  ArgObject.request rfl ArgObject.caller_word (ArgObject.denied_fields ArgObject.denied_eq)

theorem arguments_request (n : Nat) :
    (F.spec_object_define_own_prop_4 (pointer n) F.lit19 ArgObject.denied F.false_0).val =
      ArgObject.define n arguments Accessor.restricted :=
  ArgObject.request rfl spelling (ArgObject.denied_fields ArgObject.denied_eq)

end JsProof.JSCert.Source.Creation

#print axioms JsProof.JSCert.Source.Creation.constructor_ok
#print axioms JsProof.JSCert.Source.Creation.prototype_ok
#print axioms JsProof.JSCert.Source.Creation.arguments_ok
#print axioms JsProof.JSCert.Source.Creation.constructor_word
#print axioms JsProof.JSCert.Source.Creation.prototype_word
#print axioms JsProof.JSCert.Source.Creation.measure_eq
#print axioms JsProof.JSCert.Source.Creation.link_eq
#print axioms JsProof.JSCert.Source.Creation.arity_request
#print axioms JsProof.JSCert.Source.Creation.back_request
#print axioms JsProof.JSCert.Source.Creation.forward_request
#print axioms JsProof.JSCert.Source.Creation.caller_request
#print axioms JsProof.JSCert.Source.Creation.arguments_request
