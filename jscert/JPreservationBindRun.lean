import JPreservationBindAssign

/-!
Trace inversion gives the exact post-store of every environment-binding
derivation. No state equality or cleanliness assumption on its output is
required from a caller.
-/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false


private theorem first {x xs} (ih : ∀ j ∈ x :: xs, Checked j) : Checked x :=
  ih _ (.head _)

private theorem second {x y xs} (ih : ∀ j ∈ x :: y :: xs, Checked j) : Checked y :=
  ih _ (.tail _ (.head _))

private theorem action {s c e o xs} (step : Action (.expr s c e o) xs)
    (proof : ∀ j ∈ xs, Trace j) (ih : ∀ j ∈ xs, Checked j) :
    Check s.val c.val e.val o.val := by
  cases step with
  | other skip =>
    intro _ _ _ _ i _ _ _ _ code
    change watch e.val.tag = false at skip
    rw [code] at skip
    exact False.elim (Bool.noConfusion (skip.symm.trans i.watched))
  | red_expr_abort _ _ ex out extracts guard _ =>
    exact not_abrupt (e := e.val) (x := o.val) (congrArg Subtype.val extracts) guard
  | red_expr_this =>
    exact outside (tag := "expr_this") (xs := []) r277 rfl
  | red_expr_literal _ _ l _ _ =>
    exact outside (tag := "expr_literal") (xs := [l.val]) r256 rfl
  | red_spec_to_boolean _ _ x _ _ =>
    exact outside (tag := "spec_to_boolean") (xs := [x.val]) r864 rfl
  | red_spec_returns _ _ out =>
    exact outside (tag := "spec_returns") (xs := [o.val]) r856 rfl
  | red_spec_env_record_create_mutable_binding _ _ _ _ _ _ _ _ eq reads =>
    exact create_action (congrArg Subtype.val eq) reads (first ih)
  | red_spec_env_record_create_mutable_binding_1_decl_indom _ _ _ _ _ _ _ _ eq =>
    exact declare_action (congrArg Subtype.val eq)
  | red_spec_env_record_create_mutable_binding_1_object =>
    exact declare_not_object
  | red_spec_env_record_set_mutable_binding _ _ _ _ _ _ _ _ reads =>
    exact store_action reads (first ih)
  | red_spec_env_record_set_mutable_binding_1_decl_mutable _ _ _ _ _ _ _ _ _ _ old _ =>
    exact assign_action old (proof _ (.head _)).agrees
  | red_spec_env_record_set_mutable_binding_1_decl_non_mutable _ _ _ _ _ _ _ _ _ _ old bad =>
    exact assign_not_frozen old bad
  | red_spec_env_record_set_mutable_binding_1_object =>
    exact assign_not_object
  | red_spec_env_record_create_set_mutable_binding =>
    exact start_action (first ih) (second ih)
  | red_spec_env_record_create_set_mutable_binding_1 =>
    exact created_action (first ih)

theorem verified {j} (h : Trace j) : Checked j := by
  induction h with
  | @infer g _ step proof ih =>
    cases g with
    | expr => exact action step proof ih
    | _ => exact True.intro

def request (n : Nat) (k v : T) :=
  T.node "spec_env_record_create_set_mutable_binding" [index n,k,absent,v,no]

theorem requested {s c k v n} {st : St} {cx : Ctx} {e : E .t_ext_expr} {o : Out}
    (ready : Ready s c k v n) (h : Trace (.expr st cx e o))
    (store : st.val = opened s n) (context : cx.val = c) (code : e.val = request n k v) :
    o.val = normalOut (written s n k v) emptyRV := by
  have run : Check st.val cx.val e.val o.val := verified h
  rw [store,context] at run
  exact run ready .start code

end JsProof.JSCert.Typed.Invariant.Catch
