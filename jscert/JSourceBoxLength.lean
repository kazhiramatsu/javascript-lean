import JSourceBoxAlloc

/-! Carry the allocation into object_set_property with the exact
    constant data descriptor used by the original conversion rule.
    Its typed heap read sees the same length record as the pinned model. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


open Typed.Invariant Typed.Invariant.Window Typed.Invariant.Script.Global
open Typed.Invariant.Control Typed.Routing



open Typed.Invariant.Script.StringSteps

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
variable {word str : Text} {locn : T}

open Typed.Total.Heap
variable {l : E .t_object_loc} {o : Object} {c m : T} {out : Getter}

def StringBox.name : Text := [108,101,110,103,116,104]

def StringBox.length (s : Text) :=
  Descriptor.data (.primitive (.number (Number.ofNat s.length))) false false false

theorem StringBox.name_valid : Text.Valid StringBox.name := by
  intro n h
  simp [StringBox.name] at h
  omega

theorem StringBox.literal : F.lit27 = HeapReplay.key StringBox.name_valid := Subtype.ext rfl

attribute [local irreducible] JsProof.JSCert.Concrete.op

def StringBox.measured (valid : Text.Valid str) : E .t_attributes :=
  F.attributes_data_intro_constant_1 (F.JsNumber_of_int_1 (F.String_length_1
    (ByteIndex.asString str valid)))

theorem StringBox.measure (valid : Text.Valid str) :
    StringBox.measured valid = HeapReplay.attribute (StringBox.length str) := by
  have n : (F.JsNumber_of_int_1
      (F.String_length_1 (ByteIndex.asString str valid))).val =
      num (Number.ofNat str.length) := by
    change op {} "JsNumber.of_int" [(F.String_length_1 (ByteIndex.asString str valid)).val] = _
    rw [stringLength (u := str) (s := ByteIndex.asString str valid) rfl]
    exact compute_eq r62 (single_ok (by simp [T.ok])) rfl
  have p : Payload (num (Number.ofNat str.length)) := payload_literal (.number _)
  apply Subtype.ext
  change op {} "attributes_data_of" [op {} "attributes_data_intro_constant"
    [op {} "value_prim" [op {} "prim_number"
      [(F.JsNumber_of_int_1 (F.String_length_1 (ByteIndex.asString str valid))).val]]]] =
    .attr (StringBox.length str)
  rw [n,p.prim_number,p.value_prim,
    compute_eq (v := .attr (StringBox.length str)) r99 (single_ok p.1) rfl]
  exact compute_eq r100 (single_ok (by simp [T.ok])) rfl

def StringBox.final (valid : Text.Valid str) : E .t_state :=
  (StringBox.ready valid).put StringBox.name_valid (StringBox.length str)

theorem StringBox.installs (valid : Text.Valid str) (target : E .t_state) :
    holds (F.object_set_property_5 (StringBox.intermediate valid) (StringBox.pointer valid)
      F.lit27 (StringBox.measured valid) target) ↔ target = StringBox.final valid := by
  rw [StringBox.literal,StringBox.measure]
  exact (StringBox.ready valid).set_iff _ _ _

theorem StringBox.base (str : Text) :
    StringBox.table.put Assign.lengthKey (StringBox.length str) =
      StringIndex.base (some 70) str := rfl

theorem StringBox.after (valid : Text.Valid str) :
    HeapReplay.Ready (StringBox.final valid) (StringBox.pointer valid)
      (StringIndex.base (some 70) str) sampleClass.val (StringReplay.methods str) :=
  (StringBox.ready valid).afterPut StringBox.name_valid (StringBox.length str)

theorem StringBox.layout (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength) :
    StringOwn.Layout (StringBox.final valid) (StringBox.pointer valid)
      (StringIndex.base (some 70) str) sampleClass.val (StringReplay.methods str) str :=
  ⟨StringBox.after valid,rfl,rfl,valid,size⟩

theorem StringBox.length_shared (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (cfg : Input) (cx : E .t_execution_ctx) :
    StringOwn.Shared cfg (StringBox.final valid) cx (StringBox.pointer valid) F.lit27 := by
  rw [StringBox.literal]
  exact StringOwn.table (StringBox.layout valid size) StringBox.name_valid
    (d := StringBox.length str) rfl cfg cx

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringBox.name_valid
#print axioms JsProof.JSCert.Source.StringBox.literal
#print axioms JsProof.JSCert.Source.StringBox.measure
#print axioms JsProof.JSCert.Source.StringBox.installs
#print axioms JsProof.JSCert.Source.StringBox.base
#print axioms JsProof.JSCert.Source.StringBox.after
#print axioms JsProof.JSCert.Source.StringBox.layout
#print axioms JsProof.JSCert.Source.StringBox.length_shared
