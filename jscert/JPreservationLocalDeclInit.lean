import JPreservationLocalDeclItem
import JPreservationSwitchFields

/-! Inverting execution of an initializer rules out both skipped evaluation
and the alternate constructor reserved for an absent initializer. -/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

variable {post : St} {p : E .t_expr} {req : E (.request .t_value)} {r : Branch.Receipt}

open Switch (Exact direct)
variable {name : E .t_string} {before next : St}

def bare (k : T) := pair k absent
def initialized (k y : T) := pair k (present y)

theorem Resolution.item_ran (h : Resolution cfg st cx k strict l)
    (rhs : Evaluation cfg st cx x next v)
    (write : Write cfg next cx (reference l k strict) v post) :
    Exact cfg st cx (F.stat_var_decl_item_1_3 h.place.key (F.ret_2 st (h.place.ref strict)) rhs.expr)
      (F.out_ter_2 post h.place.key) := by
  have commit : Exact cfg st cx (F.stat_var_decl_item_2_3 h.place.key (h.place.ref strict)
      (F.ret_2 next rhs.data)) (F.out_ter_2 post h.place.key) :=
    item_write (name := h.place.key) (h.place.later rhs.final rhs.frame) rhs.data write
  have ok : (F.ret_2 st (h.place.ref strict)).val.ok = true := by
    rw [h.place.delivered,answer,T.ok]
    exact both_ok rhs.state.clean (h.place.clean strict)
  refine direct (node_eq r971 (three_ok h.place.name.clean ok rhs.source.clean)) (by decide)
    (i := .stat_var_decl_item_1) rfl (by rw [h.place.delivered]; rfl)
    (.red_stat_var_decl_item_1 _ _ _ _ _ _ _ _ rhs.run commit.run) ?_
  intro term out code rule
  cases rule with
  | red_stat_var_decl_item_1 current _ _ name _ ref r _ read tail =>
    obtain ⟨same,reply,expr⟩ := triple (unwrap r971 code).2
    obtain ⟨store,base⟩ := read_answer (reply.trans (h.place.delivered strict))
    rw [show current = st from Subtype.ext store] at read tail
    have got : r = F.ret_2 next rhs.data := Subtype.ext
      ((rhs.force read expr).trans (ret_value (w := rhs.data) rhs.final rhs.result).symm)
    rw [show name = h.place.key from Subtype.ext same,
      show ref = h.place.ref strict from Subtype.ext base,got] at tail
    exact commit.unique tail

theorem initialized_eq (key : Name name.val) (expr : Source .t_expr p.val) :
    (F.sym42 name (F.Some_1 p)).val = initialized name.val p.val := by
  change op {} _ [name.val,op {} "Some" [p.val]] = _
  rw [node_eq r70 (single_ok expr.clean)]
  exact node_eq r42 (both_ok key.clean (Source.clean (.some expr)))

theorem bare_eq (key : Name name.val) :
    (F.sym42 name (@F.None_0 .t_expr)).val = bare name.val := by
  change op {} _ [name.val,op {} "None" []] = _
  rw [node_eq (k := "None") (xs := []) r69 rfl]
  exact node_eq r42 (both_ok key.clean (Source.clean (.none (a := .t_expr))))

theorem bare_item (key : Name name.val) : Exact cfg st cx
    (F.stat_var_decl_item_1 (F.sym42 name (@F.None_0 .t_expr))) (F.out_ter_2 st name) := by
  have ok : (F.sym42 name (@F.None_0 .t_expr)).val.ok = true := by
    rw [bare_eq key]
    exact Source.clean (.pair (.text key) (.none (a := .t_expr)))
  refine direct (node_eq r970 (single_ok ok)) (by decide) (i := .stat_var_decl_item) rfl rfl
    (.red_stat_var_decl_item_none _ _ _) ?_
  intro term out code rule
  cases rule with
  | red_stat_var_decl_item_none _ _ k =>
    have same := (pair_args (unwrap r42
      ((singleton (unwrap r970 code).2).trans (bare_eq key))).2).1
    rw [show k = name from Subtype.ext same]
  | red_stat_var_decl_item_some =>
    exact False.elim (some_ne_none (pair_args (unwrap r42
      ((singleton (unwrap r970 code).2).trans (bare_eq key))).2).2)

theorem Resolution.item (h : Resolution cfg st cx k strict l)
    (rhs : Evaluation cfg st cx x next v)
    (write : Write cfg next cx (reference l k strict) v post) :
    Exact cfg st cx (F.stat_var_decl_item_1 (F.sym42 h.place.key (F.Some_1 rhs.expr)))
      (F.out_ter_2 post h.place.key) := by
  have pairEq := initialized_eq (name := h.place.key) (p := rhs.expr) h.place.name rhs.source
  have ok : (F.sym42 h.place.key (F.Some_1 rhs.expr)).val.ok = true := by
    rw [pairEq]
    exact Source.clean (.pair (.text h.place.name) (.some rhs.source))
  have tail := h.item_ran rhs write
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
    rw [show expr = rhs.expr from Subtype.ext (single_present someEq),chosen] at child
    exact tail.unique child

end JsProof.JSCert.Typed.Invariant.Local
