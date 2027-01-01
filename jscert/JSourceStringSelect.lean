import JSourceString
import JSitePattern
import JSiteDispatch

/-! Every applicable rule in the execution calculus at the final string
lookup. Candidate selection is checked against all 938 rule heads. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Routing
attribute [local irreducible] JsProof.JSCert.Concrete.op

inductive ByteIndex.Last : Judgment → Prop where
  | missing (st : E .t_state) (cx : E .t_execution_ctx) (s : E .t_string) (i n : E .t_int) : holds (F.sym49 n i) →
      Execution.Guard.stringWindow s.val i.val n.val = true →
      ByteIndex.Last (.spec st cx (F.spec_string_get_own_prop_6_3 s i n)
        (F.ret_2 st F.full_descriptor_undef_0))
  | present (st : E .t_state) (cx : E .t_execution_ctx) (s : E .t_string) (i n : E .t_int) : holds (F.sym50 n i) →
      Execution.Guard.stringWindow s.val i.val n.val = true →
      ByteIndex.Last (.spec st cx (F.spec_string_get_own_prop_6_3 s i n)
        (F.ret_2 st (characterAt s i)))

theorem ByteIndex.foreign {g k args} (xs : List T)
    (r : route k xs.length = some (k,xs.length,"node"))
    (ne : k ≠ "spec_string_get_own_prop_6")
    (eq : payload g = op {} k xs)
    (code : payload g = .node "spec_string_get_own_prop_6" args) : ByteIndex.Last g :=
  False.elim (ne ((Site.node_iff r _ _).mp (eq.symm.trans code)).1)

theorem ByteIndex.candidates : Routing.candidates "spec_string_get_own_prop_6" = [37] :=
  by decide +kernel

theorem ByteIndex.invert {cfg : Input} {g args} (run : Execution.Derives cfg g)
    (code : payload g = .node "spec_string_get_own_prop_6" args) : ByteIndex.Last g := by
  cases run with
  | @infer _ xs act _ =>
    have rule : Execution.Family37 cfg g xs := by
      refine execution_only (i := 37) act ?_ ?_ ?_
      · rw [code]; exact (by decide : ("spec_string_get_own_prop_6" : String) ≠ "")
      · rw [code]
        rintro ⟨_,seen,_⟩
        change absent = present _ at seen
        exact (by decide : ("None" : String) ≠ "Some") (T.node.inj seen).1
      · rw [code]; exact ByteIndex.candidates
    cases rule with
    | red_spec_object_get_own_prop_args_obj_3 =>
      exact ByteIndex.foreign [_,_] r501 (by decide) rfl code
    | red_spec_object_get_own_prop_args_obj_2_undef =>
      exact ByteIndex.foreign [_,_,_,_,_] r500 (by decide) rfl code
    | red_spec_object_get_own_prop_args_obj_4 =>
      exact ByteIndex.foreign [_] r502 (by decide) rfl code
    | red_spec_object_get_own_prop_string =>
      exact ByteIndex.foreign [_,_,_] r833 (by decide) rfl code
    | red_spec_object_get_own_prop_string_1_attrs
    | red_spec_object_get_own_prop_string_1_undef =>
      exact ByteIndex.foreign [_,_,_] r857 (by decide) rfl code
    | red_spec_object_get_own_prop_string_2 =>
      exact ByteIndex.foreign [_,_,_] r858 (by decide) rfl code
    | red_spec_object_get_own_prop_string_3_different
    | red_spec_object_get_own_prop_string_3_same =>
      exact ByteIndex.foreign [_,_,_] r859 (by decide) rfl code
    | red_spec_object_get_own_prop_string_4 =>
      exact ByteIndex.foreign [_,_] r860 (by decide) rfl code
    | red_spec_object_get_own_prop_string_5 =>
      exact ByteIndex.foreign [_,_] r861 (by decide) rfl code
    | red_spec_object_get_own_prop_string_6_outofbounds _ _ _ _ _ bound guard =>
      exact .missing _ _ _ _ _ bound guard
    | red_spec_object_get_own_prop_string_6_inbounds _ _ _ _ _ bound guard =>
      exact .present _ _ _ _ _ bound guard
    | red_spec_ref_get_value_value
    | red_spec_ref_get_value_ref_a
    | red_spec_ref_get_value_ref_b_has_primitive_base
    | red_spec_ref_get_value_ref_b_has_not_primitive_base
    | red_spec_ref_get_value_ref_c =>
      exact ByteIndex.foreign [_] r762 (by decide) rfl code
    | red_spec_ref_get_value_ref_b_1 =>
      exact ByteIndex.foreign [_] r763 (by decide) rfl code
    | red_spec_ref_get_value_ref_c_1 =>
      exact ByteIndex.foreign [_] r764 (by decide) rfl code
    | red_spec_expr_get_value =>
      exact ByteIndex.foreign [_] r724 (by decide) rfl code
    | red_spec_expr_get_value_1 =>
      exact ByteIndex.foreign [_] r725 (by decide) rfl code
    | red_spec_lexical_env_get_identifier_ref_nil
    | red_spec_lexical_env_get_identifier_ref_cons =>
      exact ByteIndex.foreign [_,_,_] r766 (by decide) rfl code


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ByteIndex.foreign
#print axioms JsProof.JSCert.Source.ByteIndex.candidates
#print axioms JsProof.JSCert.Source.ByteIndex.invert
