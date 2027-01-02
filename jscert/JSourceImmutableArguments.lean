import JSourceImmutableCompose
import JPreservationWithLiteral
import JPreservationPropertyPost

/-! After creation the continuation initializes the captured object, exactly once. -/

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


open WithStmt (pointer boxed_value pointer_clean)

theorem Immutable.store_arguments (h : Record st.val l d)
    (live : Typed.Invariant.Value st.val (Typed.Total.Heap.address n)) :
    Response cfg post cx (.node "spec_binding_inst_arg_obj_2"
        [l,Typed.Total.Heap.address n,normalOut (Immutable.created h arguments_name).val emptyRV])
      (normalOut (Immutable.frozen h arguments_name live).val emptyRV) := by
  have start := Immutable.initial h arguments_name
  have final := Immutable.final h arguments_name live
  have write := Immutable.initialize (cfg:=cfg) (cx:=cx) h arguments_name live
  have clean := h.state.env_clean h.live
  let obj := pointer n
  let env := h.whereAt
  let done := F.out_void_1 (Immutable.frozen h arguments_name live)
  let ready := F.out_void_1 (Immutable.created h arguments_name)
  have void : ready.val = normalOut (Immutable.created h arguments_name).val emptyRV :=
    Catch.void_eq start.state
  have finish : done.val = normalOut (Immutable.frozen h arguments_name live).val emptyRV :=
    Catch.void_eq final.state
  refine ⟨⟨F.spec_binding_inst_arg_obj_2_3 env obj ready,done,?_,finish,
    .red_spec_binding_inst_arg_obj_2 env post _ cx obj done ?_⟩,?_⟩
  · change op {} "spec_binding_inst_arg_obj_2" [l,Typed.Total.Heap.address n,ready.val] = _
    rw [void]
    exact node_eq r523 (three_ok clean (pointer_clean _)
      (Outcome.clean (.terminated start.state (.normal .empty))))
  · refine (write.iff ?_).mpr finish
    change op {} "spec_env_record_initialize_immutable_binding"
      [l,F.lit19.val,(WithStmt.boxed n).val] = _
    rw [spelling,boxed_value]
    exact node_eq r710 (three_ok clean arguments_name.clean (pointer_clean _))
  · intro e out run code
    cases at_spec_binding_inst_arg_obj_2 run code (quiet_normal rfl start.state .empty) with
    | red_spec_binding_inst_arg_obj_2 ptr _ mid _ addr _ later =>
      obtain ⟨p,v,s⟩ := triple (unwrap r523 code).2
      have same : mid = Immutable.created h arguments_name := Subtype.ext (Catch.void_input s)
      have a : addr = pointer n := Subtype.ext v
      rw [same,a] at later
      apply write.force later
      change op {} "spec_env_record_initialize_immutable_binding"
        [ptr.val,F.lit19.val,(WithStmt.boxed n).val] = _
      rw [p,spelling,boxed_value]
      exact node_eq r710 (three_ok clean arguments_name.clean (pointer_clean _))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Immutable.store_arguments
