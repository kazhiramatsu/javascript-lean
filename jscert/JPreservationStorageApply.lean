import JPreservationStorageLayout

/-!
Values returned by generated helper signatures can also be nested inside
a state, an execution context, or a reply. Reduce each operation on
clean arguments. The shared constructor lemma handles rejecting inputs.
-/
namespace JsProof.JSCert.Typed.Invariant.Shape
open Concrete Total Window Storage
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

/-- Collect typed arguments in source order before examining the computation. -/
def Protect (k : String) (t : Ty) (seen : List T) : List Ty → Prop
  | [] => seen.all T.ok = true → Valid t (op {} k seen)
  | a :: ts => ∀ x, Valid a x → Protect k t (seen ++ [x]) ts

theorem supplied {k t ts xs} (args : AllValid ts xs) (seen : List T)
    (h : Protect k t seen ts) : Valid t (op {} k (seen ++ xs)) := by
  induction args generalizing seen with
  | nil =>
    rw [List.append_nil]
    exact construct h
  | cons head _ ih =>
    have next := ih (seen ++ [_]) (h _ head)
    rwa [List.append_assoc,List.singleton_append] at next

theorem materialized {k ts t xs} (kind : Exposes k ts t) (args : AllValid ts xs) :
    Valid t (op {} k xs) := by
  apply supplied args []
  cases kind with
  | attributes_accessor_get_1 =>
    intro x _ ok
    exact getter x ok
  | attributes_accessor_set_1 =>
    intro x _ ok
    exact setter x ok
  | attributes_data_value_1 =>
    intro x _ ok
    exact data_field x ok
  | descriptor_value_1 =>
    intro x _ ok
    exact descriptor_field x ok
  | env_record_write_3 =>
    intro s hs l _ e _ ok
    rw [compute_eq (v := envWrite s l e) r182 ok rfl]
    exact SafeState.env hs l e
  | env_record_write_decl_env_5 =>
    intro s hs l _ x _ m _ v _ ok
    rw [compute_eq (v := if (getKey (s.atN 1) l).tag == "env_record_decl" then
      envWrite s l (envDecl (putKey ((getKey (s.atN 1) l).atN 0) x (pair m v))) else s) r183 ok rfl]
    split
    · exact SafeState.env hs _ _
    · exact hs
  | execution_ctx_initial_1 =>
    intro b _ ok
    rw [compute_eq (v := ctx rootLex rootLex (pre "prealloc_global") b) r186 ok rfl]
    rfl
  | execution_ctx_intro_same_3 =>
    intro l _ v hv b _ ok
    rw [compute_eq (v := ctx l l v b) r187 ok rfl]
    exact hv
  | execution_ctx_this_binding_1 =>
    intro c hc ok
    rw [compute_eq (v := c.atN 2) r190 ok rfl]
    exact hc
  | execution_ctx_with_lex_2 =>
    intro c hc l _ ok
    rw [compute_eq (v := c.replaceAt 0 l) r192 ok rfl]
    change Fixed ((c.replaceAt 0 l).atN 2)
    rw [untouched _ _ (by decide)]
    exact hc
  | execution_ctx_with_lex_same_2 =>
    intro c hc l _ ok
    rw [compute_eq (v := (c.replaceAt 0 l).replaceAt 1 l) r193 ok rfl]
    change Fixed (((c.replaceAt 0 l).replaceAt 1 l).atN 2)
    rw [untouched _ _ (by decide),untouched _ _ (by decide)]
    exact hc
  | lexical_env_alloc_decl_2 =>
    intro s hs l _ ok
    rw [compute_eq (v := allocEnv s l (envDecl nilV)) r306 ok rfl]
    exact allocated_env hs _ _
  | lexical_env_alloc_object_4 =>
    intro s hs l _ o _ b _ ok
    rw [compute_eq (v := allocEnv s l (envObj o b)) r307 ok rfl]
    exact allocated_env hs _ _
  | object_alloc_2 =>
    intro s hs o ho ok
    exact allocated_object hs ho ok
  | object_for_args_object_6 =>
    intro o ho m _ g _ h _ d _ r _ ok
    rw [compute_eq (v := setSlots o [
      ("object_parameter_map_",present m),("object_get_",g),("object_get_own_prop_",h),
      ("object_define_own_prop_",d),("object_delete_",r)]) r339 ok rfl]
    exact SafeObject.batch ho _ rfl
  | object_for_array_2 =>
    intro o ho v _ ok
    rw [compute_eq (v := setSlot o "object_define_own_prop_" v) r340 ok rfl]
    exact SafeObject.other ho (by decide) v
  | object_new_2 =>
    intro p _ c _ ok
    rw [compute_eq (v := newObject p c) r350 ok rfl]
    exact fun _ mem => False.elim (List.not_mem_nil mem)
  | object_set_class_2 =>
    intro o ho c _ ok
    rw [compute_eq (v := o.replaceAt 1 c) r362 ok rfl]
    exact SafeObject.elsewhere ho (by decide) c
  | object_set_extensible_2 =>
    intro o ho b _ ok
    rw [compute_eq (v := Concrete.modify o (fun a => {a with extensible := b == yes})) r363 ok rfl]
    exact SafeObject.modify ho _
  | object_with_extension_2 =>
    intro o ho b _ ok
    rw [compute_eq (v := Concrete.modify o (fun a => {a with extensible := b == yes})) r368 ok rfl]
    exact SafeObject.modify ho _
  | object_set_proto_2 =>
    intro o ho p _ ok
    rw [compute_eq (v := Concrete.modify o (fun a => {a with
      prototype := if p == nullV then none else p.acc?.join})) r365 ok rfl]
    exact SafeObject.modify ho _
  | object_with_primitive_value_2 =>
    intro o ho v hv ok
    rw [compute_eq (v := setSlot o primitiveKey (present v)) r372 ok rfl]
    exact SafeObject.primitive ho hv
  | object_with_details_8 =>
    intro o ho s _ p _ c _ t _ b _ a _ m _ ok
    rw [compute_eq (v := setSlots o [
      ("object_scope_",s),("object_formal_parameters_",p),("object_code_",c),
      ("object_target_function_",t),("object_bound_this_",b),
      ("object_bound_args_",a),("object_parameter_map_",m)]) r367 ok rfl]
    exact SafeObject.batch ho _ rfl
  | object_with_get_2 =>
    intro o ho v _ ok
    rw [compute_eq (v := setSlot o "object_get_" v) r369 ok rfl]
    exact SafeObject.other ho (by decide) v
  | object_with_get_own_property_2 =>
    intro o ho v _ ok
    rw [compute_eq (v := setSlot o "object_get_own_prop_" v) r370 ok rfl]
    exact SafeObject.other ho (by decide) v
  | object_with_invokation_4 =>
    intro o ho c _ f _ h _ ok
    rw [compute_eq (v := setSlots o [
      ("object_construct_",c),("object_call_",f),("object_has_instance_",h)]) r371 ok rfl]
    exact SafeObject.batch ho _ rfl
  | object_write_3 =>
    intro s hs l _ o ho ok
    rw [compute_eq (v := store s l o) r373 ok rfl]
    exact SafeState.store hs l ho
  | ret_2 =>
    intro s _ x hx ok
    rw [compute_eq (v := answer s x) r486 ok rfl]
    intro u v eq
    obtain ⟨rfl,rfl⟩ := pair_args (T.node.inj eq).2
    exact hx
  | specret_val_2 =>
    intro s _ x hx ok
    rw [compute_eq (v := answer s x) r903 ok rfl]
    intro u v eq
    obtain ⟨rfl,rfl⟩ := pair_args (T.node.inj eq).2
    exact hx
  | state_initial_0 =>
    intro ok
    rw [compute_eq (v := initial) r983 ok rfl]
    exact initial_safe
  | vret_2 =>
    intro s _ x _ ok
    rw [compute_eq (v := answer s (asVal x)) r1018 ok rfl]
    intro u v eq
    obtain ⟨rfl,rfl⟩ := pair_args (T.node.inj eq).2
    exact idempotent _
  | object_proto__1 =>
    intro o _ ok
    rw [compute_eq (v := slot o "object_proto_") r358 ok rfl]
    exact safe_proto o
  | object_prim_value__1 =>
    intro o ho ok
    rw [compute_eq (v := slot o primitiveKey) r353 ok rfl]
    exact fun _ => SafeObject.read ho
  | value_object_1 =>
    intro v _ ok
    rw [compute_eq (v := asVal v) r1015 ok rfl]
    exact idempotent v
  | value_prim_1 =>
    intro v _ ok
    rw [compute_eq (v := asVal v) r1016 ok rfl]
    exact idempotent v


end JsProof.JSCert.Typed.Invariant.Shape
