import JPreservationBindCreate
import JPreservationTrace

/-!
Only the mutable branch can observe the cell from the declaration step.
The write terminal is forced by the independently verified spec_returns.
-/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false


variable {a c l k v b env o d m u x y : T}

theorem store_action (bound : op {} "env_record_binds" [a,l,env] = yes)
    (child : Check a c (op {} "spec_env_record_set_mutable_binding_1" [l,k,v,b,env]) o) :
    Check a c (op {} "spec_env_record_set_mutable_binding" [l,k,v,b]) o := by
  refine onStage .store [l,k,v,b] r711 ?_
  intro s name value n xs target ready plan args
  cases plan
  obtain ⟨el,ek,ev,eb⟩ := quad args
  rw [el] at bound
  rw [el,ek,ev,eb,read_env bound,written_read ready.alloc _ _] at child
  exact child ready .assign (node_eq r712 (five_ok (index_clean n) ready.key.clean
    ready.value.clean no_ok (decl_clean (cell_clean ready.key undef_clean))))

theorem assign_action (old : op {} "decl_env_record_binds" [d,k,m,u] = yes)
    (child : Agrees a c (op {} "spec_returns"
      [op {} "out_void" [op {} "env_record_write_decl_env" [a,l,k,m,v]]]) o) :
    Check a c (op {} "spec_env_record_set_mutable_binding_1"
      [l,k,v,b,op {} "env_record_decl" [d]]) o := by
  refine onStage .assign [l,k,v,b,op {} "env_record_decl" [d]] r712 ?_
  intro s name value n xs target ready plan args
  cases plan
  obtain ⟨el,ek,ev,_,ed⟩ := quint args
  rw [decl_same ed,ek] at old
  rw [el,ek,ev,(read_cell old).1,write_assigned ready.state ready.alloc ready.key ready.value,
    void_eq ready.finish] at child
  exact child ready.init_state ready.init_ctx (.resume ready.finish .empty)
    (node_eq r856 (single_ok ready.output_clean))

theorem assign_not_frozen (old : op {} "decl_env_record_binds" [d,k,m,u] = yes)
    (immutable : ¬op {} "mutability_is_mutable" [m] = yes) :
    Check a c (op {} "spec_env_record_set_mutable_binding_1"
      [l,k,v,b,op {} "env_record_decl" [d]]) o := by
  refine onStage .assign [l,k,v,b,op {} "env_record_decl" [d]] r712 ?_
  intro s name value n xs target ready plan args
  cases plan
  obtain ⟨_,ek,_,_,ed⟩ := quint args
  rw [decl_same ed,ek] at old
  rw [(read_cell old).1] at immutable
  exact False.elim (immutable fixed_mutable)

theorem assign_not_object :
    Check a c (op {} "spec_env_record_set_mutable_binding_1"
      [l,k,v,b,op {} "env_record_object" [x,y]]) o := by
  refine onStage .assign [l,k,v,b,op {} "env_record_object" [x,y]] r712 ?_
  intro s name value n xs target ready plan args
  cases plan
  exact False.elim (decl_ne_object (quint args).2.2.2.2)

end JsProof.JSCert.Typed.Invariant.Catch
