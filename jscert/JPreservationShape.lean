import JPreservationStorageState

/-!
A projected representation invariant for the actual Has judgment.
Values may be recovered by eliminating a list, option or pair, or by
accessing an object, a reply or an execution context. Every such path
must preserve the distinction between raw integers and Numbers.
-/
namespace JsProof.JSCert.Typed.Invariant.Shape
open Concrete Total Window
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

/-- Spine shape is additionally required for the sorts of lists used
    by statement sequences, labels, expressions and argument lists. -/
def spine : Ty → Bool
  | .t_stat | .t_element | .t_expr | .t_label | .t_value => true
  | _ => false

def needed : Ty → Bool
  | .t_res | .t_resvalue | .t_value | .t_object | .t_state | .t_execution_ctx => true
  | .opt a | .reply a => needed a
  | .seq a => spine a || needed a
  | .pair a b => needed a || needed b
  | _ => false

def Valid : Ty → T → Prop
  | .t_res, x => x.ok = true →
      ∃ k v l, x = T.node "res" [k,v,l] ∧ asVal v = v
  | .t_resvalue, x => x.ok = true → asVal x = x
  | .t_value, x => Storage.Fixed x
  | .t_execution_ctx, x => Storage.Fixed (x.atN 2)
  | .t_object, x => Storage.SafeObject x
  | .t_state, x => Storage.SafeState x
  | .reply a, x => ∀ s v, x = answer s v → Valid a v
  | .opt a, x => x ≠ absent → Valid a (x.atN 0)
  | .seq a, x => (∀ v ∈ x.args, Valid a v) ∧
      (needed (.seq a) = true → x.ok = true → x = ls x.args)
  | .pair a b, x => ∀ v w, x = pair v w → Valid a v ∧ Valid b w
  | _, _ => True

inductive AllValid : List Ty → List T → Prop where
  | nil : AllValid [] []
  | cons {a ts x xs} : Valid a x → AllValid ts xs → AllValid (a :: ts) (x :: xs)

theorem irrelevant (a : Ty) (x : T) (skip : needed a = false) : Valid a x := by
  induction a generalizing x with
  | reply _ ih => exact fun _ _ _ => ih _ skip
  | opt _ ih => exact fun _ => ih _ skip
  | seq a ih =>
    change (spine a || needed a) = false at skip
    exact ⟨fun _ _ => ih _ (Bool.or_eq_false_iff.mp skip).2,
      fun yes => False.elim (Bool.noConfusion (skip.symm.trans yes))⟩
  | pair a b ih jh =>
    change (needed a || needed b) = false at skip
    obtain ⟨left,right⟩ := Bool.or_eq_false_iff.mp skip
    exact fun _ _ _ => ⟨ih _ left,jh _ right⟩
  | t_res | t_resvalue | t_value | t_object | t_state | t_execution_ctx => cases skip
  | _ => exact True.intro

theorem fault (a : Ty) (tag : String) : Valid a (.fault tag) := by
  induction a generalizing tag with
  | opt _ ih => exact fun _ => ih "index"
  | seq => exact ⟨fun _ mem => False.elim (List.not_mem_nil mem),
      fun _ h => by simp [T.ok] at h⟩
  | pair | reply => exact fun _ _ eq => by cases eq
  | t_value | t_execution_ctx => rfl
  | t_object | t_state => exact fun _ mem => False.elim (List.not_mem_nil mem)
  | t_res | t_resvalue => exact fun h => by simp [T.ok] at h
  | _ => exact True.intro

theorem construct {a : Ty} {k : String} {xs : List T}
    (prove : xs.all T.ok = true → Valid a (op {} k xs)) : Valid a (op {} k xs) := by
  cases h : xs.all T.ok with
  | true => exact prove h
  | false =>
    have fail : op {} k xs = .fault k := by simp [op,h]
    rw [fail]
    exact fault _ _

/-- The additional typed producers whose results expose value slots. -/
inductive Exposes : String → List Ty → Ty → Prop where
  | attributes_accessor_get_1 : Exposes "attributes_accessor_get" [.t_attributes_accessor] .t_value
  | attributes_accessor_set_1 : Exposes "attributes_accessor_set" [.t_attributes_accessor] .t_value
  | attributes_data_value_1 : Exposes "attributes_data_value" [.t_attributes_data] .t_value
  | descriptor_value_1 : Exposes "descriptor_value" [.t_descriptor] (.opt .t_value)
  | env_record_write_3 : Exposes "env_record_write" [.t_state, .t_env_loc, .t_env_record] .t_state
  | env_record_write_decl_env_5 : Exposes "env_record_write_decl_env" [.t_state, .t_env_loc, .t_string, .t_mutability, .t_value] .t_state
  | execution_ctx_initial_1 : Exposes "execution_ctx_initial" [.t_bool] .t_execution_ctx
  | execution_ctx_intro_same_3 : Exposes "execution_ctx_intro_same" [(.seq .t_env_loc), .t_value, .t_bool] .t_execution_ctx
  | execution_ctx_this_binding_1 : Exposes "execution_ctx_this_binding" [.t_execution_ctx] .t_value
  | execution_ctx_with_lex_2 : Exposes "execution_ctx_with_lex" [.t_execution_ctx, (.seq .t_env_loc)] .t_execution_ctx
  | execution_ctx_with_lex_same_2 : Exposes "execution_ctx_with_lex_same" [.t_execution_ctx, (.seq .t_env_loc)] .t_execution_ctx
  | lexical_env_alloc_decl_2 : Exposes "lexical_env_alloc_decl" [.t_state, (.seq .t_env_loc)] (.pair (.seq .t_env_loc) .t_state)
  | lexical_env_alloc_object_4 : Exposes "lexical_env_alloc_object" [.t_state, (.seq .t_env_loc), .t_object_loc, .t_bool] (.pair (.seq .t_env_loc) .t_state)
  | object_alloc_2 : Exposes "object_alloc" [.t_state, .t_object] (.pair .t_object_loc .t_state)
  | object_for_args_object_6 : Exposes "object_for_args_object" [.t_object, .t_object_loc, .t_builtin_get, .t_builtin_get_own_prop, .t_builtin_define_own_prop, .t_builtin_delete] .t_object
  | object_for_array_2 : Exposes "object_for_array" [.t_object, .t_builtin_define_own_prop] .t_object
  | object_new_2 : Exposes "object_new" [.t_value, .t_string] .t_object
  | object_set_class_2 : Exposes "object_set_class" [.t_object, .t_string] .t_object
  | object_set_extensible_2 : Exposes "object_set_extensible" [.t_object, .t_bool] .t_object
  | object_with_extension_2 : Exposes "object_with_extension" [.t_object, .t_bool] .t_object
  | object_set_proto_2 : Exposes "object_set_proto" [.t_object, .t_value] .t_object
  | object_with_primitive_value_2 : Exposes "object_with_primitive_value" [.t_object, .t_value] .t_object
  | object_with_details_8 : Exposes "object_with_details" [.t_object, (.opt (.seq .t_env_loc)), (.opt (.seq .t_string)), (.opt .t_funcbody), (.opt .t_object_loc), (.opt .t_value), (.opt (.seq .t_value)), (.opt .t_object_loc)] .t_object
  | object_with_get_2 : Exposes "object_with_get" [.t_object, .t_builtin_get] .t_object
  | object_with_get_own_property_2 : Exposes "object_with_get_own_property" [.t_object, .t_builtin_get_own_prop] .t_object
  | object_with_invokation_4 : Exposes "object_with_invokation" [.t_object, (.opt .t_construct), (.opt .t_call), (.opt .t_builtin_has_instance)] .t_object
  | object_write_3 : Exposes "object_write" [.t_state, .t_object_loc, .t_object] .t_state
  | ret_2 {a} : Exposes "ret" [.t_state, a] (.reply a)
  | specret_val_2 {a} : Exposes "specret_val" [.t_state, a] (.reply a)
  | state_initial_0 : Exposes "state_initial" [] .t_state
  | vret_2 : Exposes "vret" [.t_state, .t_value] (.reply .t_value)
  | object_proto__1 : Exposes "object_proto_" [.t_object] .t_value
  | object_prim_value__1 : Exposes "object_prim_value_" [.t_object] (.opt .t_value)
  | value_object_1 : Exposes "value_object" [.t_object_loc] .t_value
  | value_prim_1 : Exposes "value_prim" [.t_prim] .t_value

/-- The complete list of operations whose output is relevant. -/
inductive Produces : String → List Ty → Ty → Prop where
  | snoc {a} : Produces "&" [.seq a,a] (.seq a)
  | concat {a} : Produces "++" [.seq a,.seq a] (.seq a)
  | append {a} : Produces "LibList.append" [.seq a,.seq a] (.seq a)
  | make {a b} : Produces "," [a,b] (.pair a b)
  | none {a} : Produces "None" [] (.opt a)
  | some {a} : Produces "Some" [a] (.opt a)
  | nil {a} : Produces "nil" [] (.seq a)
  | fallback {a} : Produces "unsome_default" [a,.opt a] a
  | cons {a} : Produces "::" [a,.seq a] (.seq a)
  | stop : Produces "res_break" [.t_label] .t_res
  | skip : Produces "res_continue" [.t_label] .t_res
  | empty : Produces "res_empty" [] .t_res
  | record : Produces "res_intro" [.t_restype,.t_resvalue,.t_label] .t_res
  | normal : Produces "res_normal" [.t_resvalue] .t_res
  | overwrite : Produces "res_overwrite_value_if_empty" [.t_resvalue,.t_res] .t_res
  | returned : Produces "res_return" [.t_resvalue] .t_res
  | raised : Produces "res_throw" [.t_resvalue] .t_res
  | extract : Produces "res_value" [.t_res] .t_resvalue
  | missing : Produces "resvalue_empty" [] .t_resvalue
  | ref : Produces "resvalue_ref" [.t_ref] .t_resvalue
  | value : Produces "resvalue_value" [.t_value] .t_resvalue
  | storage {k ts t} : Exposes k ts t → Produces k ts t

end JsProof.JSCert.Typed.Invariant.Shape
