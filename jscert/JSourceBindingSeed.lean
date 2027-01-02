import JSourceBindingMethod

/-! Steps 1–12 of the object creation rule at JsPrettyRules.v 3100.
The slot table models the actual setter ordering and is independent of
any subsequent definition of ordinary own properties. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Binding
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal nil_eq six seven eight arguments spelling
  bit_out false_bit atom_clean text_clean functions_empty variables_empty)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid ready : E .t_state} {cx : E .t_execution_ctx}
  {e : Expression} {out : E .t_out} {l : T} {fn : E .t_object_loc}
  {args : E (.seq .t_value)} {ns : E (.seq .t_string)} {env : E .t_env_loc}
  {tail : E (.seq .t_env_loc)} {vs : List Flow.Val} {cmds : List Param.Command}
  {src : String} {ptr p : T}

variable {scope : E (.seq .t_env_loc)} {bd : E .t_funcbody} {source : E .t_string}
  {o : Objects.Object} {owner capture formal function : T}

def base := F.object_new_2 F.prealloc_function_proto_0 F.lit10
def getter := F.object_with_get_2 base F.builtin_get_function_0
def callable := F.object_with_invokation_4 getter (F.Some_1 F.construct_default_0)
  (F.Some_1 F.call_default_0) (F.Some_1 F.builtin_has_instance_function_0)

def seed (scope : E (.seq .t_env_loc)) (ns : E (.seq .t_string)) (bd : E .t_funcbody) :=
  F.object_with_details_8 callable (F.Some_1 scope) (F.Some_1 ns) (F.Some_1 bd)
    F.None_0 F.None_0 F.None_0 F.None_0

def shape : Objects.Object := { prototype := some 16 }

def calls := [
  ("object_construct_",present (atom "construct_default")),
  ("object_call_",present (atom "call_default")),
  ("object_has_instance_",present (atom "builtin_has_instance_function"))]

def details (capture formal function : T) :=
  [("object_scope_",present capture),("object_formal_parameters_",present formal),
    ("object_code_",present function),("object_target_function_",absent),
    ("object_bound_this_",absent),("object_bound_args_",absent),("object_parameter_map_",absent)]

theorem base_eq : base.val = record shape (text "Function") nilV := by
  have proto : F.prealloc_function_proto_0.val = loc 16 := by
    change op {} "prealloc_function_proto" [] = _
    unfold op
    rfl
  have root : (F.value_object_1 F.prealloc_function_proto_0).val = loc 16 := by
    change op {} "value_object" [F.prealloc_function_proto_0.val] = _
    rw [proto]
    exact compute_eq r1015 (single_ok (by simp [loc,T.ok])) rfl
  have tagEq : F.lit10.val = text "Function" := by
    change op {} "\"Function\"" [] = _
    unfold op
    rfl
  change op {} "object_new" [(F.value_object_1 F.prealloc_function_proto_0).val,F.lit10.val] = _
  rw [root,tagEq]
  exact compute_eq r350 (both_ok (by simp [loc,T.ok]) (text_clean _)) rfl

theorem base_ok : IsObj base.val ∧ Keyed base.val := by
  rw [base_eq]
  exact ⟨⟨_,_,_,rfl,text_clean _,Catch.nil_ok⟩,_,_,_,rfl,List.nodup_nil⟩

theorem getter_eq :
    getter.val = setSlot base.val "object_get_" (atom "builtin_get_function") := by
  have key : F.builtin_get_function_0.val = atom "builtin_get_function" :=
    node_eq (xs := []) r130 rfl
  change op {} _ [base.val,F.builtin_get_function_0.val] = _
  rw [key]
  exact compute_eq r369 (both_ok base_ok.1.clean (atom_clean _)) rfl

theorem getter_ok : IsObj getter.val ∧ Keyed getter.val := by
  rw [getter_eq]
  exact ⟨base_ok.1.slotSet _ (atom_clean _),(base_ok.2.update _ _).1⟩

theorem wrapped {k : String} {v : T} (eq : v = atom k) :
    op {} "Some" [v] = present (atom k) := by
  rw [eq]
  exact node_eq r70 (single_ok (atom_clean k))

theorem callable_eq : callable.val = setSlots getter.val calls := by
  have ctor : F.construct_default_0.val = atom "construct_default" := node_eq (xs := []) r147 rfl
  have call : F.call_default_0.val = atom "call_default" := node_eq (xs := []) r140 rfl
  have inst : F.builtin_has_instance_function_0.val = atom "builtin_has_instance_function" :=
    node_eq (xs := []) r136 rfl
  change op {} _ [getter.val,op {} "Some" [F.construct_default_0.val],
    op {} "Some" [F.call_default_0.val],op {} "Some" [F.builtin_has_instance_function_0.val]] = _
  rw [wrapped ctor,wrapped call,wrapped inst]
  exact compute_eq r371 (Catch.four_ok getter_ok.1.clean (present_ok (atom_clean _))
    (present_ok (atom_clean _)) (present_ok (atom_clean _))) rfl

theorem callable_ok : IsObj callable.val ∧ Keyed callable.val := by
  rw [callable_eq]
  exact ⟨getter_ok.1.slots _ (by simp [calls,present,atom,T.ok]),keyed_batch getter_ok.2 _⟩

theorem call_value : slot callable.val "object_call_" = present (atom "call_default") := by
  rw [callable_eq,call_key.updates getter_ok.2]
  rfl

theorem seed_eq (c : scope.val.ok = true) (p : ns.val.ok = true) (b : bd.val.ok = true) :
    (seed scope ns bd).val = setSlots callable.val (details scope.val ns.val bd.val) := by
  change op {} "object_with_details" [callable.val,op {} "Some" [scope.val],
    op {} "Some" [ns.val],op {} "Some" [bd.val],(@F.None_0 .t_object_loc).val,
    (@F.None_0 .t_value).val,(@F.None_0 (.seq .t_value)).val,(@F.None_0 .t_object_loc).val] = _
  rw [show op {} "Some" [scope.val] = present scope.val from node_eq r70 (single_ok c),
    show op {} "Some" [ns.val] = present ns.val from node_eq r70 (single_ok p),
    show op {} "Some" [bd.val] = present bd.val from node_eq r70 (single_ok b),
    Catch.none_eq,Catch.none_eq,Catch.none_eq]
  exact compute_eq r367 (by simp [callable_ok.1.clean,present_ok c,present_ok p,
    present_ok b,Catch.none_ok]) rfl

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.base_eq
#print axioms JsProof.JSCert.Source.Binding.base_ok
#print axioms JsProof.JSCert.Source.Binding.getter_eq
#print axioms JsProof.JSCert.Source.Binding.getter_ok
#print axioms JsProof.JSCert.Source.Binding.wrapped
#print axioms JsProof.JSCert.Source.Binding.callable_eq
#print axioms JsProof.JSCert.Source.Binding.callable_ok
#print axioms JsProof.JSCert.Source.Binding.call_value
#print axioms JsProof.JSCert.Source.Binding.seed_eq
