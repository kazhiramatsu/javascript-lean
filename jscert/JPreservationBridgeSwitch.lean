import JPreservationBridgeSearch

/-!
Common framing for switches with or without a default. We keep the
modern suffix and the legacy return slot separate. In particular the
JSCert default rules need not visit exactly the modern suffix.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Cases
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}
open Posted (Jump)
open Statements (Component Grammar Law Linked)
open Switch (Exact)
open JsProof.Test262.Completions.Flow (evaluation_grows)

structure Layout where
  key : Selector
  spelling : List Lexeme
  fields : T
  branches : Path
  modern : Path
  legacy : Mark

def Layout.statement (p : Layout) : Statement :=
  .switchOn p.key.value (clauses p.branches)

def Layout.term (p : Layout) (labs : T) :=
  T.node "stat_switch" [labs,p.key.code.val,p.fields]

def Layout.words (p : Layout) :=
  [Lexeme.word "switch",.lp,p.key.val.token,.rp,.lc] ++ p.spelling ++ [.rc]

structure Valid (cfg : Input) (p : Layout) : Prop where
  source : Source .t_switchbody p.fields
  typed : Has .t_switchbody p.fields
  prepared : ∀ strict, Posted.Prepared strict p.fields
  selected : Completions.Flow.chooseCases p.key.value (clauses p.branches) = clauses p.modern
  effect : ∀ {st cx}, Start cfg st cx →
    Effect cfg st.val cx.val (p.term Loop.plain) st.val p.legacy.finish.result

variable {p : Layout} {wrapped : Bool}

theorem Valid.raw (h : Valid cfg p) :
    Source .t_stat (p.term nilV) ∧ Has .t_stat (p.term nilV) := by
  have nil : Has (.seq .t_label) nilV :=
    (compute_eq (k := "nil") (xs := []) (v := nilV) r321 rfl rfl) ▸
      (@F.nil_0 .t_label).property
  exact ⟨.node rfl (.group29 .stat_switch_3) r938
      (.args .nil (.args p.key.source (.args h.source .noArgs))),
    has_op (.group29 .stat_switch_3) (.cons nil (.cons p.key.code.property (.cons h.typed .nil)))
      (node_eq r938 (three_ok (Source.nil (a := .t_label)).clean
        p.key.source.clean h.source.clean))⟩

theorem Valid.info (h : Valid cfg p) (strict : Bool) :
    annotate (flag strict) [] (p.term nilV) = p.term Loop.plain ∧
      collectVars (p.term Loop.plain) = [] := by
  obtain ⟨key,noKey⟩ := p.key.info strict
  obtain ⟨body,noBody⟩ := h.prepared strict
  simp [Layout.term,Loop.plain,nilV,ls,emptyLab,atom,annotate,collectVars,key,noKey,body,noBody,T.args]

structure Plain where
  key : Selector
  rows : Rows

def Plain.layout (p : Plain) : Layout :=
  ⟨p.key,spelled p.rows,.node "switchbody_nodefault" [pack p.rows],
    trail p.rows,trail (pick p.key p.rows),selected (trail (pick p.key p.rows))⟩

theorem Plain.valid (p : Plain) (bridge : Projects (Execution.Derives cfg)) :
    Valid cfg p.layout := by
  have base : Start cfg F.state_initial_0 (Global.entry false) :=
    ⟨bridge,initial_typed_state,Global.entry_context false⟩
  have source : Source .t_switchbody p.layout.fields :=
    .node rfl (.group31 .switchbody_nodefault_1) r990
      (.args (table_source p.rows base) .noArgs)
  have code {st : St} {cx : Ctx} (h : Start cfg st cx) :
      (F.switchbody_nodefault_1 (table h p.rows)).val = p.layout.fields := by
    rw [Switch.plain_body (table_clean h p.rows),table_code h p.rows]
    rfl
  refine ⟨source,(code base) ▸ (F.switchbody_nodefault_1 (table base p.rows)).property,
    ?_,choose p.key p.rows,?_⟩
  · intro strict
    obtain ⟨x,y⟩ := pack_info p.rows strict
    simp [layout,Posted.Prepared,annotate,collectVars,x,y]
  · intro st cx h
    let command := F.stat_switch_3 plain p.key.code (F.switchbody_nodefault_1 (table h p.rows))
    have raw : command.val = p.layout.term Loop.plain := by
      change op {} "stat_switch" [plain.val,p.key.code.val,
        (F.switchbody_nodefault_1 (table h p.rows)).val] = _
      rw [code h]
      exact node_eq r938 (three_ok plain_clean p.key.source.clean source.clean)
    have src : Source .t_stat command.val := by
      rw [raw]
      exact .node rfl (.group29 .stat_switch_3) r938 (.args Loop.plain_source
        (.args p.key.source (.args source .noArgs)))
    rw [← raw]
    exact Switch.effect (cmd := command) src h.context (selector_runs h p.key p.rows)
      (p.layout.legacy.finish.report h.state)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Cases
