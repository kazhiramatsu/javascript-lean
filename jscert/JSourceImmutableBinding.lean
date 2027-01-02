import JSourceImmutableStrict

/-! Compose allocation with both strict arguments continuations at the original call site. -/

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

variable {fn : E .t_object_loc} {names : E (.seq .t_string)}

structure Immutable.Factory (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (fn : E .t_object_loc) (names : E (.seq .t_string)) (args : E (.seq .t_value))
    (post : E .t_state) (n : Nat) : Prop where
  receiver : fn.val.ok = true
  formal : names.val.ok = true
  values : args.val.ok = true
  scope : (F.execution_ctx_variable_env_1 cx).val.ok = true
  object : Typed.Invariant.Value post.val (Typed.Total.Heap.address n)
  creates : Response cfg st cx (.node "spec_create_arguments_object"
    [fn.val,names.val,args.val,(F.execution_ctx_variable_env_1 cx).val,yes])
    (normalOut post.val (Typed.Total.Heap.address n))

theorem Immutable.Factory.bind (make : Immutable.Factory cfg st cx fn names args post n)
    (h : Record post.val l d) (fresh : getKey d (units arguments) = absent) :
    Response cfg st cx (.node "spec_binding_inst_arg_obj" [fn.val,names.val,args.val,l,yes])
      (normalOut (Immutable.frozen h arguments_name make.object).val emptyRV) := by
  have write := Immutable.strict_arguments (cfg:=cfg) (cx:=cx) (post:=st) h fresh make.object
  let val := F.out_ter_2 post (pointer n)
  let done := F.out_void_1 (Immutable.frozen h arguments_name make.object)
  have answer : val.val = normalOut post.val (Typed.Total.Heap.address n) :=
    Immutable.returned h.state make.object
  have finish : done.val = normalOut (Immutable.frozen h arguments_name make.object).val emptyRV :=
    Catch.void_eq (Immutable.final h arguments_name make.object).state
  have key := h.state.env_clean h.live
  have clean := Catch.five_ok make.receiver make.formal make.values make.scope yes_clean
  have next := three_ok key yes_clean (normal_ok h.state make.object)
  refine ⟨⟨F.spec_binding_inst_arg_obj_5 fn names args h.whereAt F.true_0,done,
      ?_,finish,.red_spec_binding_inst_arg_obj F.true_0 val h.whereAt st cx fn names args done
        ((make.creates.iff ?_).mpr answer) ((write.iff ?_).mpr finish)⟩,?_⟩
  · change op {} "spec_binding_inst_arg_obj" [fn.val,names.val,args.val,l,F.true_0.val] = _
    rw [true_bit]
    exact node_eq r521 (Catch.five_ok make.receiver make.formal make.values key yes_clean)
  · change op {} "spec_create_arguments_object"
      [fn.val,names.val,args.val,(F.execution_ctx_variable_env_1 cx).val,F.true_0.val] = _
    rw [true_bit]
    exact node_eq r672 clean
  · change op {} "spec_binding_inst_arg_obj_1" [l,F.true_0.val,val.val] = _
    rw [true_bit,answer]
    exact node_eq r522 next
  · intro e out run code
    cases at_spec_binding_inst_arg_obj run code (quiet rfl) with
    | red_spec_binding_inst_arg_obj flag produced ptr _ _ f params vs _ first later =>
      obtain ⟨a,b,c,p,y⟩ := Catch.quint (unwrap r521 code).2
      have result := make.creates.force first (by
        change op {} "spec_create_arguments_object"
          [f.val,params.val,vs.val,(F.execution_ctx_variable_env_1 cx).val,flag.val] = _
        rw [a,b,c,y]
        exact node_eq r672 clean)
      apply write.force later
      change op {} "spec_binding_inst_arg_obj_1" [ptr.val,flag.val,produced.val] = _
      rw [p,y,result]
      exact node_eq r522 next

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Immutable.Factory.bind
