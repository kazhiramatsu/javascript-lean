import JSourceBoxLength

/-! Instantiate JsPrettyRules.v:1565–1571 and 1636–1639 in both Lean
    judgments with the real allocation and length write. The output
    carries the installed heap and the location of the new wrapper. -/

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

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Script.StringSteps

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
variable {word str : Text} {locn : T}

open Typed.Total.Heap
variable {l : E .t_object_loc} {o : Object} {c m : T} {out : Getter}

def StringBox.reply (valid : Text.Valid str) : E .t_out :=
  F.out_ter_2 (StringBox.final valid) (StringBox.pointer valid)

def StringBox.make (valid : Text.Valid str) (cx : E .t_execution_ctx) : Judgment :=
  .expr F.state_initial_0 cx (F.spec_prim_new_object_1 (ByteIndex.asString str valid))
    (StringBox.reply valid)

def StringBox.coerce (valid : Text.Valid str) (cx : E .t_execution_ctx) : Judgment :=
  .expr F.state_initial_0 cx (F.spec_to_object_1 (ByteIndex.asString str valid))
    (StringBox.reply valid)

theorem StringBox.created (cfg : Input) (cx : E .t_execution_ctx) (valid : Text.Valid str) :
    Typed.Derives cfg (StringBox.make valid cx) ∧
    Execution.Derives cfg (StringBox.make valid cx) :=
  ⟨Typed.Derives.red_spec_prim_new_object_string F.state_initial_0 cx
      (ByteIndex.asString str valid) (StringBox.intermediate valid) (StringBox.final valid)
      (StringBox.pointer valid) (StringBox.link valid) ((StringBox.installs valid _).mpr rfl),
    Execution.Derives.red_spec_prim_new_object_string F.state_initial_0 cx
      (ByteIndex.asString str valid) (StringBox.intermediate valid) (StringBox.final valid)
      (StringBox.pointer valid) (StringBox.link valid) ((StringBox.installs valid _).mpr rfl)⟩

theorem StringBox.not_nullish (valid : Text.Valid str) :
    ¬ (F.prim_string_1 (ByteIndex.asString str valid) = F.prim_undef_0 ∨
       F.prim_string_1 (ByteIndex.asString str valid) = F.prim_null_0) := by
  have p : Payload (units str) := payload_literal (.text _)
  intro same
  rcases same with eq | eq
  · have val : op {} "prim_string" [units str] = op {} "prim_undef" [] := congrArg Subtype.val eq
    rw [p.prim_string,compute_eq (v := undef) r441 rfl rfl] at val
    cases val
  · have val : op {} "prim_string" [units str] = op {} "prim_null" [] := congrArg Subtype.val eq
    rw [p.prim_string,compute_eq (v := nullV) r438 rfl rfl] at val
    cases val

theorem StringBox.converted (cfg : Input) (cx : E .t_execution_ctx) (valid : Text.Valid str) :
    Typed.Derives cfg (StringBox.coerce valid cx) ∧
    Execution.Derives cfg (StringBox.coerce valid cx) := by
  obtain ⟨old,checked⟩ := StringBox.created cfg cx valid
  exact ⟨Typed.Derives.red_spec_to_object_prim F.state_initial_0 cx _ _
      (StringBox.not_nullish valid) old,
    Execution.Derives.red_spec_to_object_prim F.state_initial_0 cx _ _
      (StringBox.not_nullish valid) checked⟩

theorem StringBox.returns (valid : Text.Valid str) :
    (StringBox.reply valid).val = normalOut (StringBox.final valid).val (loc 65537) := by
  have clean : (loc 65537).ok = true := by simp [loc,T.ok]
  have normal : (result "normal" (loc 65537)).ok = true := by
    simp [result,atom,emptyLab,T.ok,loc,Concrete.asVal]
  change op {} "out_ter" [(StringBox.final valid).val,
    op {} "res_normal" [op {} "resvalue_value" [op {} "value_object" [loc 65537]]]] = _
  rw [compute_eq (v := loc 65537) r1015 (single_ok clean) rfl,
    compute_eq (v := loc 65537) r485 (single_ok clean) rfl,
    compute_eq (v := result "normal" (loc 65537)) r472 (single_ok clean) rfl]
  exact compute_eq r379 (both_ok (StringBox.after valid).state normal) rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringBox.created
#print axioms JsProof.JSCert.Source.StringBox.not_nullish
#print axioms JsProof.JSCert.Source.StringBox.converted
#print axioms JsProof.JSCert.Source.StringBox.returns
