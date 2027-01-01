import JPreservationLocalPath

/-!
Resolve identifiers in the context's lexical environment. The strictness
bit comes from that same context. The variable environment is intentionally
not consulted here (in particular, it can differ inside a catch).
-/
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

variable {p : E (.request .t_ref)} {r : E (.reply .t_ref)} {q raw : T}
  {xs : List T} {b : Bool}

theorem lexical {c : T} (h : Context s c) : Chain s (c.atN 0) := by
  cases h with
  | mk _ lex _ _ _ => exact lex

theorem identify (state : StateOK st.val) (hc : Context st.val cx.val)
    (key : Name k) (bit : cx.val.atN 3 = flag strict) :
    op {} "spec_identifier_resolution" [cx.val,k] =
      .node "spec_lexical_env_get_identifier_ref" [ls (cx.val.atN 0).args,k,flag strict] := by
  have projected : op {} "spec_identifier_resolution" [cx.val,k] =
      .node "spec_lexical_env_get_identifier_ref" [cx.val.atN 0,k,cx.val.atN 3] :=
    compute_eq r765 (both_ok (hc.clean state) key.clean) rfl
  rw [projected,bit]
  exact congrArg (fun arg => T.node "spec_lexical_env_get_identifier_ref" [arg,k,flag strict])
    (lexical hc).list

structure Resolution (cfg : Input) (st : St) (cx : Ctx) (k : T) (strict : Bool) (l : T) : Prop where
  context : Context st.val cx.val
  mode : cx.val.atN 3 = flag strict
  search : Search cfg st cx k (cx.val.atN 0).args l

theorem Resolution.place (h : Resolution cfg st cx k strict l) : Place st.val l k :=
  h.search.place

theorem Resolution.query (h : Resolution cfg st cx k strict l) :
    Query cfg st cx .t_ref (op {} "spec_identifier_resolution" [cx.val,k])
      (answer st.val (reference l k strict)) := by
  rw [identify h.place.state h.context h.place.name h.mode]
  exact h.search.resolves (lexical h.context).live

theorem Resolution.unique {strict' : Bool} (h : Resolution cfg st cx k strict l)
    (other : Resolution cfg st cx k strict' q) : strict = strict' ∧ l = q := by
  obtain ⟨p,r,term,reply,step⟩ := h.query.existsRun
  have same := (T.node.inj ((other.query.force step term).symm.trans reply)).2
  have ref := (pair_args same).2
  have address := (triple (T.node.inj ref).2).1
  have eq := h.mode.symm.trans other.mode
  exact ⟨by injection eq with e; injection e with e; injection e,
    (singleton (T.node.inj address).2).symm⟩

theorem Cell.shadows (h : Cell st.val l d k free v) (hc : Context st.val cx.val)
    (bit : cx.val.atN 3 = flag strict) (stack : (cx.val.atN 0).args = l :: xs) :
    Resolution cfg st cx k strict l :=
  ⟨hc,bit,by rw [stack]; exact .hit h.place h.asked⟩

theorem Record.outward (h : Record st.val q d) (miss : getKey d k = absent)
    (next : Search cfg st cx k xs l) : Search cfg st cx k (q :: xs) l :=
  .skip ⟨h.state,h.live,next.place.name⟩ (h.skipped next.place.name miss) next

def identifier (k : T) := T.node "expr_identifier" [k]

theorem Place.result (h : Place st.val l k) (strict : Bool) :
    (F.out_ter_2 st (h.ref strict)).val = normalOut st.val (reference l k strict) := by
  change op {} "out_ter" [st.val,op {} "res_normal"
    [(F.resvalue_ref_1 (h.ref strict)).val]] = _
  rw [h.box]
  exact emit_normal h.state (.reference (h.valid strict))

theorem Place.delivered (h : Place st.val l k) (strict : Bool) :
    (F.ret_2 st (h.ref strict)).val = answer st.val (reference l k strict) :=
  compute_eq r486 (both_ok h.state.clean (h.clean strict)) rfl

theorem Place.finish (h : Place st.val l k) (step : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "expr_identifier_1" [answer st.val (reference l k strict)]) :
    out.val = normalOut st.val (reference l k strict) := by
  cases at_expr_identifier_1 step code (quiet rfl) with
  | red_expr_identifier_1 _ post _ found =>
    obtain ⟨state,term⟩ := read_answer (singleton (unwrap r250 code).2)
    rw [show post = st from Subtype.ext state,show found = h.ref strict from Subtype.ext term]
    exact h.result _

theorem Resolution.response (h : Resolution cfg st cx k strict l) :
    Response cfg st cx (identifier k) (normalOut st.val (reference l k strict)) := by
  have ok := h.place
  constructor
  · exact ⟨F.expr_identifier_1 ok.key,F.out_ter_2 st (ok.ref strict),
      node_eq r249 (single_ok ok.name.clean),ok.result strict,
      .red_expr_identifier st cx ok.key (F.ret_2 st (ok.ref strict)) _
        ((h.query.iff (p := F.spec_identifier_resolution_2 cx ok.key) rfl).mpr (ok.delivered strict))
        (.red_expr_identifier_1 _ _ _ _)⟩
  · intro term output run code
    cases at_expr_identifier run code (quiet rfl) with
    | red_expr_identifier _ _ name r _ resolve done =>
      have same := singleton (unwrap r249 code).2
      have lookup := h.query.force resolve (by
        change op {} _ [cx.val,name.val] = _
        rw [same])
      apply ok.finish done
      change op {} "expr_identifier_1" [r.val] = _
      rw [lookup]
      exact node_eq r250 (single_ok (show (answer st.val (reference l k strict)).ok = true
        by unfold answer; rw [T.ok]; exact both_ok ok.state.clean (ok.clean strict)))

end JsProof.JSCert.Typed.Invariant.Local
