import JPreservationLocalFetch
import JPreservationCanonical

/-!
A normal expression contract for arbitrary executions. This tracks both
the state after GetValue and the actual value, including object identity.
It can be applied to any occurrence of the expression at that entry.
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

structure Evaluation (cfg : Input) (st : St) (cx : Ctx) (x : T) (post : St) (v : T) : Prop where
  state : StateOK st.val
  context : Context st.val cx.val
  source : Source .t_expr x
  typed : Has .t_expr x
  final : StateOK post.val
  frame : Later st.val post.val
  result : Value post.val v
  read : Query cfg st cx .t_value (fetch x) (answer post.val v)

def Evaluation.expr (h : Evaluation cfg st cx x post v) : E .t_expr := ⟨x,h.typed⟩
def Evaluation.data (h : Evaluation cfg st cx x post v) : E .t_value := ⟨v,h.result.typed⟩

theorem Evaluation.run (h : Evaluation cfg st cx x post v) :
    Execution.Derives cfg (.spec st cx (F.spec_expr_get_value_1 h.expr) (F.ret_2 post h.data)) :=
  (h.read.iff (p := F.spec_expr_get_value_1 h.expr) (node_eq r724
    (single_ok h.source.clean))).mpr (ret_value h.final h.result)

theorem Evaluation.force (h : Evaluation cfg st cx x post v)
    (step : Execution.Derives cfg (.spec st cx (F.spec_expr_get_value_1 p) r))
    (input : p.val = x) : r.val = answer post.val v := by
  apply h.read.force step
  change op {} _ [p.val] = _
  rw [input]
  exact node_eq r724 (single_ok h.source.clean)

theorem Evaluation.preserved (h : Evaluation cfg st cx x post v)
    (step : Execution.Derives cfg (.spec st cx req r))
    (code : req.val = fetch x) :
    InputOK (.spec st cx req r) ∧ OutputOK (.spec st cx req r) ∧
      ReplyAdvances st.val r.val ∧ Context post.val cx.val := by
  have reply := h.read.force step code
  have input : Code st.val (.request .t_value) req.val := by
    rw [code]
    exact .node (.group23 .spec_expr_get_value_1) r724 (.args (.source h.source) .noArgs)
  refine ⟨entered h.state h.context input,?_,?_,h.context.later h.frame⟩
  · change r.val.ok = true ∧ Reply .t_value r.val
    rw [reply]
    exact ⟨answer_ok h.final (by rw [Value_asVal h.result]; exact h.result),
      .returned h.final (.value h.result)⟩
  · rw [reply]
    exact h.frame

theorem pure_read (state : StateOK st.val) (context : Context st.val cx.val)
    (bridge : Projects (Execution.Derives cfg)) (value : Value st.val v) :
    Query cfg st cx .t_value (.node "spec_get_value" [v]) (answer st.val v) := by
  let w : E .t_value := ⟨v,value.typed⟩
  refine ⟨⟨F.spec_get_value_1 (F.resvalue_value_1 w),F.ret_2 st w,?_,
    ret_value state value,.red_spec_ref_get_value_value _ _ _⟩,?_⟩
  · change op {} "spec_get_value" [op {} "resvalue_value" [v]] = _
    rw [compute_eq (v := asVal v) r485 (single_ok value.clean) rfl,Value_asVal value]
    exact node_eq r762 (single_ok value.clean)
  · intro p r run code
    exact ((Fetch.get value).exact_all (j := .spec st cx p r) state context
      (congrArg (Command.run st.val cx.val (.request .t_value)) code) (bridge.trace run)).2.2

theorem evaluated (state : StateOK st.val) (context : Context st.val cx.val)
    (bridge : Projects (Execution.Derives cfg)) (atom : Atom cx.val x v) :
    Evaluation cfg st cx x st v := by
  obtain ⟨p,w,rfl,rfl,steps⟩ := atom.fetch state context
  exact ⟨state,context,atom.source,p.property,state,.refl _,atom.value context,
    ⟨⟨_,_,node_eq r724 (single_ok atom.source.clean),ret_value state (atom.value context),
      steps.execution cfg⟩,fun {req result} run code =>
      ((Fetch.read atom).exact_all (j := .spec st cx req result) state context
        (congrArg (Command.run st.val cx.val (.request .t_value)) code) (bridge.trace run)).2.2⟩⟩

theorem Resolution.read (h : Resolution cfg st cx k strict l)
    (cell : Cell st.val l d k free v) : Evaluation cfg st cx (identifier k) st v :=
  ⟨cell.state,h.context,identifier_source cell.name,identifier_typed cell.name,cell.state,
    .refl _,cell.value,h.fetch cell⟩

end JsProof.JSCert.Typed.Invariant.Local
