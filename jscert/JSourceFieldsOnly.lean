import JSourceFieldsHead

/-! Exclude alternative answers for the unchanged-property case.
The routing theorem covers all execution constructors. We need an
explicit case split only for the single matching family. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Routing
attribute [local irreducible] JsProof.JSCert.Concrete.op

def Field.Preserved : Judgment → Prop
  | .expr s _ _ o => o = F.out_ter_2 s F.true_0
  | _ => False

theorem Field.family {cfg : Input} {g xs} (r : Execution.Family14 cfg g xs)
    (h : Field.Included (payload g)) : Field.Preserved g := by
  cases r with
  | red_spec_object_default_value_1_default =>
    exact (Field.foreign (k:="spec_object_default_value_1") (xs:=[_,_,_]) r781 (by decide) h).elim
  | red_spec_object_default_value_2 =>
    exact (Field.foreign (k:="spec_object_default_value_2") (xs:=[_,_,_]) r782 (by decide) h).elim
  | red_spec_object_default_value_3 =>
    exact (Field.foreign (k:="spec_object_default_value_3") (xs:=[_,_]) r783 (by decide) h).elim
  | red_spec_object_default_value_4 =>
    exact (Field.foreign (k:="spec_object_default_value_4") (xs:=[]) r784 (by decide) h).elim
  | red_spec_object_default_value_sub_1 =>
    exact (Field.foreign (k:="spec_object_default_value_sub_1") (xs:=[_,_,_]) r785 (by decide) h).elim
  | red_spec_object_default_value_sub_2_not_callable =>
    exact (Field.foreign (k:="spec_object_default_value_sub_2") (xs:=[_,_,_]) r786 (by decide) h).elim
  | red_spec_object_default_value_sub_2_callable =>
    exact (Field.foreign (k:="spec_object_default_value_sub_2") (xs:=[_,_,_]) r786 (by decide) h).elim
  | red_spec_object_default_value_sub_3_prim =>
    exact (Field.foreign (k:="spec_object_default_value_sub_3") (xs:=[_,_]) r787 (by decide) h).elim
  | red_spec_object_default_value_sub_3_object =>
    exact (Field.foreign (k:="spec_object_default_value_sub_3") (xs:=[_,_]) r787 (by decide) h).elim
  | red_spec_object_define_own_prop_1_default =>
    exact (Field.foreign (k:="spec_object_define_own_prop_1") (xs:=[_,_,_,_,_]) r789 (by decide) h).elim
  | red_spec_object_define_own_prop_2 =>
    exact (Field.foreign (k:="spec_object_define_own_prop_2") (xs:=[_,_,_,_,_]) r790 (by decide) h).elim
  | red_spec_object_define_own_prop_3_undef_false _ _ l k d b _ =>
    exact (Field.not_missing (l:=l) (k:=k) (d:=d) (b:=b) (ext:=F.false_0) h).elim
  | red_spec_object_define_own_prop_3_undef_true _ _ l k d b _ _ _ _ =>
    exact (Field.not_missing (l:=l) (k:=k) (d:=d) (b:=b) (ext:=F.true_0) h).elim
  | red_spec_object_define_own_prop_3_includes => exact rfl
  | red_spec_object_define_own_prop_3_not_include _ _ l k a d b _ ext no =>
    exact (no (Field.must_include (l:=l) (k:=k) (a:=a) (d:=d) (b:=b) (ext:=ext) h)).elim
  | red_spec_object_define_own_prop_4_reject =>
    exact (Field.foreign (k:="spec_object_define_own_prop_4") (xs:=[_,_,_,_,_]) r792 (by decide) h).elim
  | red_spec_object_define_own_prop_4_not_reject =>
    exact (Field.foreign (k:="spec_object_define_own_prop_4") (xs:=[_,_,_,_,_]) r792 (by decide) h).elim
  | red_spec_object_define_own_prop_5_generic =>
    exact (Field.foreign (k:="spec_object_define_own_prop_5") (xs:=[_,_,_,_,_]) r793 (by decide) h).elim
  | red_spec_object_define_own_prop_5_a =>
    exact (Field.foreign (k:="spec_object_define_own_prop_5") (xs:=[_,_,_,_,_]) r793 (by decide) h).elim
  | red_spec_object_define_own_prop_6a_reject =>
    exact (Field.foreign (k:="spec_object_define_own_prop_6a") (xs:=[_,_,_,_,_]) r794 (by decide) h).elim
  | red_spec_object_define_own_prop_6a_accept =>
    exact (Field.foreign (k:="spec_object_define_own_prop_6a") (xs:=[_,_,_,_,_]) r794 (by decide) h).elim
  | red_spec_object_define_own_prop_5_b =>
    exact (Field.foreign (k:="spec_object_define_own_prop_5") (xs:=[_,_,_,_,_]) r793 (by decide) h).elim
  | red_spec_object_define_own_prop_6b_false_reject =>
    exact (Field.foreign (k:="spec_object_define_own_prop_6b") (xs:=[_,_,_,_,_]) r795 (by decide) h).elim
  | red_spec_object_define_own_prop_6b_false_accept =>
    exact (Field.foreign (k:="spec_object_define_own_prop_6b") (xs:=[_,_,_,_,_]) r795 (by decide) h).elim

theorem Field.only {cfg : Input} {g : Judgment} (h : Field.Included (payload g))
    (derivation : Execution.Derives cfg g) : Field.Preserved g := by
  cases derivation with
  | infer step _ => exact Field.family (Field.dispatch step h) h

theorem Field.all_outcomes {cfg : Input} (s : E .t_state) (c : E .t_execution_ctx)
    {l : E .t_object_loc} {k : E .t_string} {old : Descriptor} {d : Fields}
    {b ext : E .t_bool} (hl : l.val.ok = true) (hk : k.val.ok = true)
    (hb : b.val.ok = true) (he : ext.val.ok = true)
    (inc : Field.contains (Fields.full old) d = true) (o : E .t_out) :
    Execution.Derives cfg (.expr s c (Field.request l k old d b ext) o) ↔
      o = F.out_ter_2 s F.true_0 := by
  constructor
  · intro run
    exact Field.only (g := .expr s c (Field.request l k old d b ext) o)
      (Field.hit hl hk hb he inc) run
  · rintro rfl
    exact Execution.Derives.red_spec_object_define_own_prop_3_includes s c l k
      (Field.attr old) (Field.desc d) b ext ((Field.includes_iff old d).mpr inc)

theorem Field.no_false {cfg : Input} (s : E .t_state) (c : E .t_execution_ctx)
    {l : E .t_object_loc} {k : E .t_string} {ext : E .t_bool}
    (hs : s.val.ok = true) (hl : l.val.ok = true) (hk : k.val.ok = true)
    (he : ext.val.ok = true) (en : Bool) :
    ¬Execution.Derives cfg (.expr s c
      (Field.request l k (.data (Field.numeric Bits.q0) false en false)
        (Field.patch Bits.q1) F.false_0 ext)
      (F.out_ter_2 s F.false_0)) := by
  have hf : F.false_0.val.ok = true := by
    change (op {} "false" []).ok = true
    rw [routedCompute {} [] r286 rfl]
    exact (show no.ok = true from by simp [no,flag,T.ok])
  have inc := (Field.contains_iff Bits.q0 Bits.q1 false en false).mpr (.inr Bits.payloads.2.2.2)
  rw [Field.includes_iff] at inc
  intro run
  have ans := (Field.all_outcomes s c hl hk hf he inc _).mp run
  exact Field.separate s hs ans.symm

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Field.family
#print axioms JsProof.JSCert.Source.Field.only
#print axioms JsProof.JSCert.Source.Field.all_outcomes
#print axioms JsProof.JSCert.Source.Field.no_false
