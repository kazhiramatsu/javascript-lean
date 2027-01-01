import JSourceFieldsData
import JExecutionIntro

/-! Existing-property execution at the precise internal entry point of
JsPrettyRules.v:1991. The caller supplies the existing descriptor after
lookup. These derivations do not postulate a successful lookup, a parser
or a new error object. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Values Execution

def Field.request (l : E .t_object_loc) (k : E .t_string) (old : Descriptor)
    (d : Fields) (fail ext : E .t_bool) : E .t_ext_expr :=
  F.spec_object_define_own_prop_3_6 l k (Field.desc d) fail
    (F.full_descriptor_some_1 (Field.attr old)) ext

theorem Field.bool_out (s : E .t_state) (clean : s.val.ok = true) (b : E .t_bool)
    (value : Bool) (hb : b.val = flag value) :
    (F.out_ter_2 s b).val = .node "out_ter" [s.val, result "normal" (flag value)] := by
  change op {} "out_ter" [s.val, op {} "res_normal" [op {} "resvalue_value"
    [op {} "value_prim" [op {} "prim_bool" [b.val]]]]] = _
  have p : Payload (flag value) := by exact ⟨by simp [flag,T.ok], by cases value <;> decide, fun _ h => by cases h⟩
  rw [hb, p.prim_bool, p.value_prim, p.resvalue_value, wrap s.val _ p,
      raw_out _ _ p.1, clean, p.normal]
  rfl

theorem Field.separate (s : E .t_state) (clean : s.val.ok = true) :
    F.out_ter_2 s F.true_0 ≠ F.out_ter_2 s F.false_0 := by
  intro eq
  have eq' := congrArg Subtype.val eq
  rw [Field.bool_out s clean F.true_0 true rfl, Field.bool_out s clean F.false_0 false rfl] at eq'
  simp [result,Concrete.asVal,flag] at eq'

variable {cfg : Input} (s : E .t_state) (c : E .t_execution_ctx) (l : E .t_object_loc)
  (k : E .t_string)

theorem Field.existing (x y : Binary64) (w en conf : Bool) (fail ext : E .t_bool)
    (eq : x = y ∨ Bits.isNaN x ∧ Bits.isNaN y) :
    Execution.Derives cfg (.expr s c
      (Field.request l k (.data (Field.numeric x) w en conf) (Field.patch y) fail ext)
      (F.out_ter_2 s F.true_0)) :=
  Execution.Derives.red_spec_object_define_own_prop_3_includes _ _ _ _ _ _ _ _
    ((Field.contains_iff x y w en conf).mpr eq)

theorem Field.rejects (x y : Binary64) (en : Bool) (fail ext : E .t_bool)
    (ne : ¬(x = y ∨ Bits.isNaN x ∧ Bits.isNaN y)) (o : E .t_out)
    (reject : Execution.Derives cfg (.expr s c (F.spec_object_define_own_prop_reject_1 fail) o)) :
    Execution.Derives cfg (.expr s c
      (Field.request l k (.data (Field.numeric x) false en false) (Field.patch y) fail ext) o) := by
  let old := Field.data (Field.numeric x) false en false
  apply Execution.Derives.red_spec_object_define_own_prop_3_not_include s c l k
    (F.attributes_data_of_1 old) (Field.desc (Field.patch y)) fail o ext
  · exact mt (Field.contains_iff x y false en false).mp ne
  apply Execution.Derives.red_spec_object_define_own_prop_4_not_reject
  · exact Field.flags (.data (Field.numeric x) false en false) y
  apply Execution.Derives.red_spec_object_define_own_prop_5_b
  · exact Field.patch_data y
  exact Execution.Derives.red_spec_object_define_own_prop_6b_false_reject _ _ _ _ _ _ _ _
    ((Field.changed_iff x y false en false).mpr ⟨rfl,rfl,ne⟩) reject

theorem Field.frozen (x y : Binary64) (en : Bool) (ext : E .t_bool)
    (ne : ¬(x = y ∨ Bits.isNaN x ∧ Bits.isNaN y)) :
    Execution.Derives cfg (.expr s c
      (Field.request l k (.data (Field.numeric x) false en false) (Field.patch y) F.false_0 ext)
      (F.out_ter_2 s F.false_0)) :=
  Field.rejects s c l k x y en _ ext ne _
    (Execution.Derives.red_spec_object_define_own_prop_reject s c _ _
      (Execution.Derives.red_spec_error_or_cst_false s c F.native_error_type_0 F.false_0))

theorem Field.frozen_throw (x y : Binary64) (en : Bool) (ext : E .t_bool)
    (ne : ¬(x = y ∨ Bits.isNaN x ∧ Bits.isNaN y)) (o : E .t_out)
    (raised : Execution.Derives cfg (.expr s c (F.spec_error_1 F.native_error_type_0) o)) :
    Execution.Derives cfg (.expr s c
      (Field.request l k (.data (Field.numeric x) false en false) (Field.patch y) F.true_0 ext) o) :=
  Field.rejects s c l k x y en _ ext ne _
    (Execution.Derives.red_spec_object_define_own_prop_reject s c _ _
      (Execution.Derives.red_spec_error_or_cst_true s c F.native_error_type_0 F.false_0 o raised))

theorem Field.mismatch (en : Bool) (ext : E .t_bool) :
    Execution.Derives cfg (.expr s c
      (Field.request l k (.data (Field.numeric Bits.q0) false en false)
        (Field.patch Bits.q1) F.false_0 ext)
      (F.out_ter_2 s F.true_0)) :=
  Field.existing s c l k _ _ _ _ _ _ _ (.inr Bits.payloads.2.2.2)

theorem Field.zero_rejected (a : External Binary64) (ha : Bits.Assumptions a)
    (en : Bool) (ext : E .t_bool) :
    Execution.Derives cfg (.expr s c
      (Field.request l k (.data (Field.numeric a.zero) false en false)
        (Field.patch a.neg_zero) F.false_0 ext)
      (F.out_ter_2 s F.false_0)) := by
  apply Field.frozen
  rintro (same | ⟨nz,_⟩)
  · exact ha.distinct same
  · exact (Bits.nan_excludes_zero ha _ nz).1 rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Field.bool_out
#print axioms JsProof.JSCert.Source.Field.separate
#print axioms JsProof.JSCert.Source.Field.existing
#print axioms JsProof.JSCert.Source.Field.rejects
#print axioms JsProof.JSCert.Source.Field.frozen
#print axioms JsProof.JSCert.Source.Field.frozen_throw
#print axioms JsProof.JSCert.Source.Field.mismatch
#print axioms JsProof.JSCert.Source.Field.zero_rejected
