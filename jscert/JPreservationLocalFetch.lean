import JPreservationLocalResolve
import JPreservationWithGet

/-!
Lift an expression result and a GetValue query to spec_expr_get_value.
The latter starts in the expression's post-state. This also allows an
abrupt reply or a different store as the final observation.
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

variable {post : St} {p : E .t_expr} {req : E (.request .t_value)} {r : Branch.Receipt}

def fetch (x : T) := T.node "spec_expr_get_value" [x]

theorem identifier_source (key : Name k) : Source .t_expr (identifier k) :=
  .node rfl (.group11 .expr_identifier_1) r249 (.args (.text key) .noArgs)

theorem identifier_typed (key : Name k) : Has .t_expr (identifier k) :=
  has_op (.group11 .expr_identifier_1) (.cons key.typed .nil) (node_eq r249 (single_ok key.clean))

theorem follow_get (state : StateOK post.val) (normal : Normal post.val v)
    (read : Query cfg post cx .t_value (.node "spec_get_value" [v]) y)
    (step : Execution.Derives cfg (.spec st cx req r))
    (code : req.val = .node "spec_expr_get_value_1" [normalOut post.val v]) :
    r.val = y := by
  cases WithStmt.at_spec_expr_get_value_1 step code (quiet_normal rfl state normal) with
  | red_spec_expr_get_value_1 _ next _ a _ tail =>
    obtain ⟨same,slot⟩ := Shape.read_slot a.property normal state (singleton (unwrap r725 code).2)
    rw [show next = post from Subtype.ext same] at tail
    apply read.force tail
    change op {} "spec_get_value" [a.val] = _
    rw [slot]
    exact node_eq r762 (single_ok (normal.clean state))

theorem Response.fetch (term : Response cfg st cx x (normalOut post.val v))
    (source : Source .t_expr x) (typed : Has .t_expr x)
    (state : StateOK post.val) (normal : Normal post.val v)
    (read : Query cfg post cx .t_value (.node "spec_get_value" [v]) y) :
    Query cfg st cx .t_value (fetch x) y := by
  constructor
  · obtain ⟨_,result,_,eq,_⟩ := read.existsRun
    let a : E .t_resvalue := ⟨v,normal.typed state⟩
    let e : E .t_expr := ⟨x,typed⟩
    exact ⟨F.spec_expr_get_value_1 e,result,node_eq r724 (single_ok source.clean),eq,
      .red_spec_expr_get_value st cx e (F.out_ter_2 post a) _
        ((term.iff (e := e) rfl).mpr (emit_normal state normal))
        (.red_spec_expr_get_value_1 _ _ _ _ _
          ((read.iff (p := F.spec_get_value_1 a)
            (node_eq r762 (single_ok (normal.clean state)))).mpr eq))⟩
  · intro req r run code
    cases WithStmt.at_spec_expr_get_value run code (quiet rfl) with
    | red_spec_expr_get_value _ _ _ o _ seen child =>
      have result := term.force seen (singleton (unwrap r724 code).2)
      apply follow_get state normal read child
      change op {} _ [o.val] = _
      rw [result]
      exact node_eq r725 (single_ok (Outcome.clean (.terminated state (.normal normal))))

theorem Resolution.fetch (h : Resolution cfg st cx k strict l) (cell : Cell st.val l d k free v) :
    Query cfg st cx .t_value (fetch (identifier k)) (answer st.val v) :=
  h.response.fetch (identifier_source cell.name) (identifier_typed cell.name)
    cell.state (.reference (h.place.valid strict)) (cell.get strict)

theorem Resolution.reject_alias (h : Resolution cfg st cx k strict l)
    {q : T} {p : E (.request .t_ref)} {r : E (.reply .t_ref)} {bit : Bool}
    (neq : l ≠ q) (term : p.val = op {} "spec_identifier_resolution" [cx.val,k])
    (alias : r.val = answer st.val (reference q k bit)) :
    ¬Execution.Derives cfg (.spec st cx p r) := by
  intro run
  have chosen := h.query.force run term
  have ref := (pair_args (T.node.inj (chosen.symm.trans alias)).2).2
  exact neq (singleton (T.node.inj (triple (T.node.inj ref).2).1).2)

theorem Cell.reject_outer (h : Cell st.val l d k free v)
    {xs : List T} (hc : Context st.val cx.val) (bit : cx.val.atN 3 = flag strict)
    (stack : (cx.val.atN 0).args = l :: xs)
    {q a : T} {other : Bool} (_outer : Cell st.val q a k other y) (behind : q ∈ xs) (neq : v ≠ y)
    (term : req.val = fetch (identifier k)) (reply : r.val = answer st.val y) :
    ¬Execution.Derives cfg (.spec st cx req r) ∧ q ≠ l := by
  have unique := (lexical hc).unique
  rw [stack] at unique
  refine ⟨?_,fun eq => (List.nodup_cons.mp unique).1 (eq ▸ behind)⟩
  intro run
  have actual := ((h.shadows hc bit stack).fetch h).force run term
  exact neq (pair_args (T.node.inj (actual.symm.trans reply)).2).2

end JsProof.JSCert.Typed.Invariant.Local
