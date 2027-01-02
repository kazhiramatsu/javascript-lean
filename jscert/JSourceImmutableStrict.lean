import JSourceImmutableArguments

/-! Install the returned arguments object in a strict function frame. -/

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

theorem Immutable.returned (state : StateOK st.val)
    (live : Typed.Invariant.Value st.val (Typed.Total.Heap.address n)) :
    (F.out_ter_2 st (pointer n)).val = normalOut st.val (Typed.Total.Heap.address n) := by
  change op {} "out_ter" [st.val,op {} "res_normal"
    [op {} "resvalue_value" [(WithStmt.boxed n).val]]] = _
  rw [boxed_value]
  exact emit_value state (v := Typed.Total.Heap.address n) live

theorem Immutable.strict_arguments (h : Record st.val l d)
    (fresh : getKey d (units arguments) = absent)
    (live : Typed.Invariant.Value st.val (Typed.Total.Heap.address n)) :
    Response cfg post cx (.node "spec_binding_inst_arg_obj_1"
        [l,yes,normalOut st.val (Typed.Total.Heap.address n)])
      (normalOut (Immutable.frozen h arguments_name live).val emptyRV) := by
  have start := Immutable.initial h arguments_name
  have final := Immutable.final h arguments_name live
  have write := Immutable.create (cfg:=cfg) (cx:=cx) h arguments_name fresh
  have store := Immutable.store_arguments (cfg:=cfg) (cx:=cx) (post:=st) h live
  have clean := h.state.env_clean h.live
  let done := F.out_void_1 (Immutable.frozen h arguments_name live)
  let ready := F.out_void_1 (Immutable.created h arguments_name)
  have void : ready.val = normalOut (Immutable.created h arguments_name).val emptyRV :=
    Catch.void_eq start.state
  have finish : done.val = normalOut (Immutable.frozen h arguments_name live).val emptyRV :=
    Catch.void_eq final.state
  have enter : ∀ a : E .t_env_loc, a.val = l →
      (F.spec_env_record_create_immutable_binding_2 a F.lit19).val =
        .node "spec_env_record_create_immutable_binding" [l,units arguments] := by
    intro a eq
    change op {} "spec_env_record_create_immutable_binding" [a.val,F.lit19.val] = _
    rw [eq,spelling]
    exact node_eq r694 (both_ok clean arguments_name.clean)
  have next : ∀ (a : E .t_env_loc) (o : E .t_out), a.val = l → o.val = ready.val →
      (F.spec_binding_inst_arg_obj_2_3 a (pointer n) o).val =
        .node "spec_binding_inst_arg_obj_2"
          [l,Typed.Total.Heap.address n,normalOut (Immutable.created h arguments_name).val emptyRV] := by
    intro a o eq ho
    change op {} "spec_binding_inst_arg_obj_2" [a.val,Typed.Total.Heap.address n,o.val] = _
    rw [eq,ho,void]
    exact node_eq r523 (three_ok clean (pointer_clean _)
      (Outcome.clean (.terminated start.state (.normal .empty))))
  refine ⟨⟨F.spec_binding_inst_arg_obj_1_3 h.whereAt F.true_0 (F.out_ter_2 st (pointer n)),done,
    ?_,finish,.red_spec_binding_inst_arg_obj_1_strict ready h.whereAt post st cx (pointer n) done
      ((write.iff (enter _ rfl)).mpr void) ((store.iff (next _ _ rfl rfl)).mpr finish)⟩,?_⟩
  · change op {} "spec_binding_inst_arg_obj_1"
      [l,F.true_0.val,(F.out_ter_2 st (pointer n)).val] = _
    rw [true_bit,Immutable.returned h.state live]
    exact node_eq r522 (three_ok clean yes_clean (normal_ok h.state live))
  · intro e out run code
    cases at_spec_binding_inst_arg_obj_1 run code (quiet_normal rfl h.state (.value live)) with
    | red_spec_binding_inst_arg_obj_1_strict created ptr _ mid _ addr _ first later =>
      obtain ⟨p,_,observed⟩ := triple (unwrap r522 code).2
      obtain ⟨s,a⟩ := WithStmt.read_out observed
      have same : mid = st := Subtype.ext s
      have obj : addr = pointer n := Subtype.ext (WithStmt.read_as r1015 rfl a)
      rw [same] at first later
      rw [obj] at later
      exact store.force later (next _ _ p ((write.force first (enter _ p)).trans void.symm))
    | red_spec_binding_inst_arg_obj_1_not_strict =>
      have eq := (triple (unwrap r522 code).2).2.1
      rw [false_bit] at eq
      cases eq

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Immutable.returned
#print axioms JsProof.JSCert.Source.Immutable.strict_arguments
