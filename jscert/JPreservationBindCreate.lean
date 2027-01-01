import JPreservationBindPlan

/-!
Inversion of the first three environment clauses. A newly allocated
record cannot be routed to the object branch.
-/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false


variable {a c l k opt v b env o x y t d : T}

theorem no_ok : no.ok = true := Primitive.clean (.boolean false)
theorem none_ok : absent.ok = true := by simp [absent,atom,T.ok]
theorem nil_ok : nilV.ok = true := by simp [nilV,atom,T.ok]
theorem flag_false : F.false_0.val = no :=
  compute_eq (k := "false") (xs := []) (v := no) r286 rfl rfl
theorem flag_skip : F.throw_irrelevant_0.val = no :=
  compute_eq (k := "throw_irrelevant") (xs := []) (v := no) r994 rfl rfl
theorem none_eq {α} : (F.None_0 (a := α)).val = absent :=
  node_eq (k := "None") (xs := []) r69 rfl

theorem undefined_value : (F.value_prim_1 F.undef_0).val = Concrete.undef := by
  have prim : F.undef_0.val = Concrete.undef :=
    compute_eq (k := "undef") (xs := []) (v := Concrete.undef) r1012 rfl rfl
  change op {} "value_prim" [F.undef_0.val] = _
  rw [prim]
  exact compute_eq r1016 (single_ok undef_clean) rfl

theorem create_action (defaulted : b = op {} "unsome_default" [F.false_0.val,opt])
    (bound : op {} "env_record_binds" [a,l,env] = yes)
    (child : Check a c (op {} "spec_env_record_create_mutable_binding_1" [l,k,b,env]) o) :
    Check a c (op {} "spec_env_record_create_mutable_binding" [l,k,opt]) o := by
  refine onStage .create [l,k,opt] r695 ?_
  intro s name value n xs target ready plan args
  cases plan
  obtain ⟨el,ek,eo⟩ := triple args
  rw [flag_false,eo,default_false] at defaulted
  rw [el] at bound
  rw [el,ek,defaulted,read_env bound,opened_read ready.alloc] at child
  exact child ready .declare (node_eq r696
    (four_ok (index_clean n) ready.key.clean no_ok (decl_clean nil_ok)))

theorem declare_action
    (written_eq : t = op {} "env_record_write_decl_env"
      [a,l,k,op {} "mutability_of_bool" [b],(F.value_prim_1 F.undef_0).val]) :
    Check a c (op {} "spec_env_record_create_mutable_binding_1"
      [l,k,b,op {} "env_record_decl" [d]]) (op {} "out_void" [t]) := by
  refine onStage .declare [l,k,b,op {} "env_record_decl" [d]] r696 ?_
  intro s name value n xs target ready plan args
  cases plan
  obtain ⟨el,ek,eb,_⟩ := quad args
  rw [written_eq,el,ek,eb,fixed_binding,undefined_value,write_new ready.state ready.alloc ready.key]
  exact void_eq ready.init_state

theorem declare_not_object :
    Check a c (op {} "spec_env_record_create_mutable_binding_1"
      [l,k,b,op {} "env_record_object" [x,y]]) o := by
  refine onStage .declare [l,k,b,op {} "env_record_object" [x,y]] r696 ?_
  intro s name value n xs target ready plan args
  cases plan
  exact False.elim (decl_ne_object (quad args).2.2.2)

theorem start_action
    (first : Check a c (op {} "spec_env_record_create_mutable_binding" [l,k,opt]) x)
    (second : Check a c (op {} "spec_env_record_create_set_mutable_binding_1" [x,l,k,v,b]) o) :
    Check a c (op {} "spec_env_record_create_set_mutable_binding" [l,k,opt,v,b]) o := by
  refine onStage .start [l,k,opt,v,b] r699 ?_
  intro s name value n xs target ready plan args
  cases plan
  obtain ⟨el,ek,eo,ev,eb⟩ := quint args
  rw [el,ek,eo] at first
  have initialized := first ready .create
    (node_eq r695 (three_ok (index_clean n) ready.key.clean none_ok))
  rw [initialized,el,ek,ev,eb] at second
  exact second ready .created (node_eq r700
    (five_ok ready.created_clean (index_clean n) ready.key.clean ready.value.clean no_ok))

theorem created_action
    (child : Check t c (op {} "spec_env_record_set_mutable_binding" [l,k,v,b]) o) :
    Check a c (op {} "spec_env_record_create_set_mutable_binding_1"
      [op {} "out_void" [t],l,k,v,b]) o := by
  refine onStage .created [op {} "out_void" [t],l,k,v,b] r700 ?_
  intro s name value n xs target ready plan args
  cases plan
  obtain ⟨et,el,ek,ev,eb⟩ := quint args
  rw [void_input et,el,ek,ev,eb] at child
  exact child ready .store (node_eq r711
    (four_ok (index_clean n) ready.key.clean ready.value.clean no_ok))

end JsProof.JSCert.Typed.Invariant.Catch
