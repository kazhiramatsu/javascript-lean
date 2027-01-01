import JSourceGlobalRun
import JPreservationGlobalOwn

/-! Invert the internal definition after the descriptor read. A successful
reply cannot route to an abrupt-completion rule. The state inside it and
the descriptor both matter, including for an alternative derivation. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Script.Global
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {x : E .t_ext_expr} {out : E .t_out} {a b : T} {u : List Nat}
  {old : Descriptor} {d : Fields}

theorem Global.finish (ha : a.ok = true) (hb : b.ok = true)
    (inc : Field.contains (Fields.full old) d = true)
    (run : Execution.Derives cfg (.expr st cx x out))
    (code : x.val = .node "spec_object_define_own_prop_2"
      [a,units u,.fields d,b,answer st.val (.attr old)]) :
    out = F.out_ter_2 st F.true_0 := by
  cases at_spec_object_define_own_prop_2 run code (Script.Global.quiet rfl) with
  | red_spec_object_define_own_prop_2 _ st' _ ptr key desc fail attrs ext _ probe next =>
    have eq := (unwrap r790 code).2
    simp only [List.cons.injEq] at eq
    obtain ⟨locEq,keyEq,descEq,failEq,retEq,_⟩ := eq
    obtain ⟨stateEq,valueEq⟩ := read_answer retEq
    have same : st' = st := Subtype.ext stateEq
    have full : attrs = F.full_descriptor_some_1 (Field.attr old) :=
      Subtype.ext (valueEq.trans (Field.full_value old).symm)
    have patch : desc = Field.desc d := Subtype.ext descEq
    have guard : op {} "object_extensible" [st'.val,ptr.val,ext.val] = yes := probe
    have valid := Window.inputs (show (op {} "object_extensible" [st'.val,ptr.val,ext.val]).ok = true
      by rw [guard]; simp [yes,flag,T.ok])
    have he : ext.val.ok = true := List.all_eq_true.mp valid _ (by simp)
    rw [same,full,patch] at next
    exact (Field.all_outcomes st cx (l := ptr) (k := key) (b := fail) (ext := ext)
      (locEq ▸ ha) (keyEq ▸ text_clean u) (failEq ▸ hb) he inc out).mp next

theorem Global.choose_default (state : StateOK st.val)
    (here : DescriptorAt st.val a u (some old)) (hb : b.ok = true)
    (inc : Field.contains (Fields.full old) d = true)
    (run : Execution.Derives cfg (.expr st cx x out))
    (code : x.val = .node "spec_object_define_own_prop_1"
      [atom "builtin_define_own_prop_default",a,units u,.fields d,b]) :
    out = F.out_ter_2 st F.true_0 := by
  cases at_spec_object_define_own_prop_1 run code (Script.Global.quiet rfl) with
  | red_spec_object_define_own_prop_1_default _ _ ptr key desc fail _ reply own next =>
    have eq := (unwrap r789 code).2
    simp only [List.cons.injEq] at eq
    obtain ⟨_,locEq,keyEq,descEq,failEq,_⟩ := eq
    have observed : reply.val = answer st.val (.attr old) := by
      apply own_known state here own
      change op {} "spec_object_get_own_prop" [ptr.val,key.val] = _
      rw [locEq,keyEq]
      exact node_eq r832 (both_ok here.valid (text_clean u))
    apply Global.finish (u := u) here.valid hb inc next
    change op {} "spec_object_define_own_prop_2" [ptr.val,key.val,desc.val,fail.val,reply.val] = _
    rw [locEq,keyEq,descEq,failEq,observed]
    exact node_eq r790 (by simp [List.all_cons,here.valid,text_clean,hb,answer,state.clean,T.ok])
  | red_spec_object_define_own_prop_array_1 =>
    have h := (List.cons.inj (unwrap r789 code).2).1
    exact False.elim ((by decide : ("builtin_define_own_prop_array" : String) ≠
      "builtin_define_own_prop_default") (unwrap r124 h).1)
  | red_spec_object_define_own_prop_args_obj =>
    have h := (List.cons.inj (unwrap r789 code).2).1
    exact False.elim ((by decide : ("builtin_define_own_prop_args_obj" : String) ≠
      "builtin_define_own_prop_default") (unwrap r123 h).1)


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Global.finish
#print axioms JsProof.JSCert.Source.Global.choose_default
