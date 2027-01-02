import JSourceForInitTail

/-! Resolve the binding before the right-hand side. If GetValue exits abruptly there is no assignment, even if the resolved binding would reject writes. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}


open Typed.Invariant.Script
open Switch (Exact direct)
variable {raised : E .t_out} {name : E .t_string} {ref : E .t_ref}
  {head : Local.Item} {rest : Local.Items} {a : T}
  {labs : E (.seq .t_label)} {guard change : E (.opt .t_expr)} {body : E .t_stat}

open Local
variable {k location : T}

theorem ForInit.initializer (h : Resolution cfg st cx k strict location)
    (src : Typed.Invariant.Source .t_expr e.val) (rhs : Stops cfg st cx e raised) :
    Exact cfg st cx (F.stat_var_decl_item_1_3 h.place.key (F.ret_2 st (h.place.ref strict)) e)
      raised := by
  have commit := ForInit.no_store (cfg := cfg) (st := st) (cx := cx)
    (name := h.place.key) (ref := h.place.ref strict)
    rhs.jump h.place.name.clean (h.place.clean strict)
  have ok : (F.ret_2 st (h.place.ref strict)).val.ok = true := by
    rw [h.place.delivered,Window.answer,T.ok]
    exact both_ok h.place.state.clean (h.place.clean strict)
  refine direct (node_eq r971 (three_ok h.place.name.clean ok src.clean)) (by decide)
    (i := .stat_var_decl_item_1) rfl (by rw [h.place.delivered]; rfl)
    (.red_stat_var_decl_item_1 _ _ _ _ _ _ _ _ ((rhs.iff _).mpr rfl) commit.run) ?_
  intro term out code rule
  cases rule with
  | red_stat_var_decl_item_1 current _ _ name expr ref r _ read tail =>
    obtain ⟨same,reply,exprEq⟩ := triple (unwrap r971 code).2
    obtain ⟨store,base⟩ := read_answer (reply.trans (h.place.delivered strict))
    rw [show current = st from Subtype.ext store,show expr = e from Subtype.ext exprEq] at read
    rw [show current = st from Subtype.ext store,
      show name = h.place.key from Subtype.ext same,
      show ref = h.place.ref strict from Subtype.ext base,(rhs.iff _).mp read] at tail
    exact commit.unique tail

theorem ForInit.item (h : Resolution cfg st cx k strict location)
    (src : Typed.Invariant.Source .t_expr e.val) (rhs : Stops cfg st cx e raised) :
    Exact cfg st cx (F.stat_var_decl_item_1 (F.sym42 h.place.key (F.Some_1 e))) raised := by
  have pairEq := initialized_eq (name := h.place.key) (p := e) h.place.name src
  have ok : (F.sym42 h.place.key (F.Some_1 e)).val.ok = true := by
    rw [pairEq]
    exact Typed.Invariant.Source.clean (.pair (.text h.place.name) (.some src))
  have tail := ForInit.initializer h src rhs
  refine direct (node_eq r970 (single_ok ok)) (by decide) (i := .stat_var_decl_item) rfl rfl
    (.red_stat_var_decl_item_some _ _ _ _ _ _
      ((h.query.iff (p := F.spec_identifier_resolution_2 cx h.place.key) rfl).mpr
        (h.place.delivered strict)) tail.run) ?_
  intro term out code rule
  cases rule with
  | red_stat_var_decl_item_none =>
    exact False.elim (none_ne_some (pair_args (unwrap r42
      ((singleton (unwrap r970 code).2).trans pairEq)).2).2)
  | red_stat_var_decl_item_some _ _ name expr ref _ ask child =>
    obtain ⟨key,someEq⟩ := pair_args (unwrap r42 ((singleton (unwrap r970 code).2).trans pairEq)).2
    rw [show name = h.place.key from Subtype.ext key] at ask child
    have chosen : ref = F.ret_2 st (h.place.ref strict) :=
      Subtype.ext ((h.query.force ask rfl).trans (h.place.delivered strict).symm)
    rw [show expr = e from Subtype.ext (single_present someEq),chosen] at child
    exact tail.unique child

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ForInit.initializer
#print axioms JsProof.JSCert.Source.ForInit.item
