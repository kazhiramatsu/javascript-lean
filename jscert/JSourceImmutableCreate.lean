import JSourceImmutableMarkers

/-! CreateImmutableBinding installs the uninitialized marker only when the name is absent. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}

open Typed.Total.Heap Local
open Script.Global (Expression quiet quiet_normal)
variable {post : E .t_state} {e : Expression} {out : E .t_out}
  {l d k x y a : T} {strict : Bool} {args : E (.seq .t_value)}
  {env : E .t_env_loc} {key : E .t_string}

open Script.Global (six seven nil_eq bit_out false_bit)
variable {mid : E .t_state} {xs rest : T}

variable {value : E .t_value} {m u z : T} {free : Bool}
open Script.Global (arguments spelling)

theorem Immutable.require (h : Record st.val l d) (key : Name k)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_env_record_create_immutable_binding" [l,k]) :
    getKey d k = absent ∧ out.val = normalOut (Immutable.created h key).val emptyRV := by
  cases at_spec_env_record_create_immutable_binding run code (quiet rfl) with
  | red_spec_env_record_create_immutable_binding recd _ _ ptr nm finish test fresh write =>
    obtain ⟨addr,name⟩ := pair_args (unwrap r694 code).2
    have record := Catch.read_env test
    rw [addr,h.hit] at record
    change ¬op {} "decl_env_record_indom" [recd.val,nm.val] = yes at fresh
    rw [Catch.decl_same record,name,h.contains key] at fresh
    have value := congrArg Subtype.val write
    change finish.val = op {} "env_record_write_decl_env"
      [st.val,ptr.val,nm.val,F.mutability_uninitialized_immutable_0.val,(F.value_prim_1 F.undef_0).val] at value
    rw [addr,name,Immutable.before,WithStmt.undef_value,
      h.write_eq key Immutable.waiting_ok (.primitive .undef)] at value
    exact ⟨Classical.byContradiction fresh,(congrArg (fun z => op {} "out_void" [z]) value).trans
      (Catch.void_eq (Immutable.initial h key).state)⟩

theorem Immutable.create (h : Record st.val l d) (key : Name k) (fresh : getKey d k = absent) :
    Response cfg st cx (.node "spec_env_record_create_immutable_binding" [l,k])
      (normalOut (Immutable.created h key).val emptyRV) := by
  let name : E .t_string := ⟨k,key.typed⟩
  refine ⟨⟨F.spec_env_record_create_immutable_binding_2 h.whereAt name,
    F.out_void_1 (Immutable.created h key),
    node_eq r694 (both_ok (h.state.env_clean h.live) key.clean),
    Catch.void_eq (Immutable.initial h key).state,
    .red_spec_env_record_create_immutable_binding _ _ _ _ _ _ h.presence ?_ ?_⟩,
    fun run code => (Immutable.require h key run code).2⟩
  · exact fun hit => (h.contains key).mp hit fresh
  · apply Subtype.ext
    change Local.set st.val l d k Immutable.waiting Concrete.undef = op {} "env_record_write_decl_env"
      [st.val,l,k,F.mutability_uninitialized_immutable_0.val,(F.value_prim_1 F.undef_0).val]
    rw [Immutable.before,WithStmt.undef_value]
    exact (h.write_eq key Immutable.waiting_ok (.primitive .undef)).symm

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Immutable.require
#print axioms JsProof.JSCert.Source.Immutable.create
