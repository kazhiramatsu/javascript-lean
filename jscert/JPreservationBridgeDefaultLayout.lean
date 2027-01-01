import JPreservationBridgeDefaultChoice

/-! Exactly one default divides an arbitrary pair of case lists.
    Both semantics refer to the same discriminant, bodies and order. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.DefaultCases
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
open Cases
open Switch.Defaults

structure Parts where
  left : Rows
  middle : Segment
  right : Rows

def Parts.index (p : Parts) := trail p.left ++ marked p.middle p.right

def Parts.words (p : Parts) :=
  spelled p.left ++ [.word "default",.colon] ++ p.middle.words ++ spelled p.right

def Parts.fields (p : Parts) :=
  T.node "switchbody_withdefault" [pack p.left,ls p.middle.terms,pack p.right]

def Parts.term (p : Parts) (h : Start cfg st cx) :=
  F.switchbody_withdefault_3 (table h p.left) (p.middle.body h) (table h p.right)

theorem Parts.source (p : Parts) (h : Start cfg st cx) :
    Source .t_switchbody p.fields :=
  .node rfl (.group31 .switchbody_withdefault_3) r991
    (.args (table_source p.left h) (.args (p.middle.block h).syntaxOK
      (.args (table_source p.right h) .noArgs)))

theorem Parts.code (p : Parts) (h : Start cfg st cx) : (p.term h).val = p.fields := by
  rw [term,Switch.default_body (table_clean h p.left) (p.middle.clean h) (table_clean h p.right),
    table_code h p.left,table_code h p.right]
  rfl

theorem Parts.info (p : Parts) (strict : Bool) : Posted.Prepared strict p.fields := by
  obtain ⟨l,lv⟩ := pack_info p.left strict
  obtain ⟨d,dv⟩ := p.middle.info strict
  obtain ⟨r,rv⟩ := pack_info p.right strict
  simp [fields,Posted.Prepared,annotate,collectVars,l,d,r,lv,dv,rv]

structure Split where
  key : Selector
  parts : Parts

def Split.layout (s : Split) : Layout :=
  let p := s.parts
  let suffix := pick s.key p.left
  ⟨s.key,p.words,p.fields,p.index,modern s.key p.middle p.right suffix,
    legacy s.key p.middle p.right suffix⟩

theorem Split.valid (s : Split) (bridge : Projects (Execution.Derives cfg)) :
    Valid cfg s.layout := by
  have base : Start cfg F.state_initial_0 (Global.entry false) :=
    ⟨bridge,initial_typed_state,Global.entry_context false⟩
  let p := s.parts
  have typed : Has .t_switchbody p.fields := (p.code base) ▸ (p.term base).property
  refine ⟨p.source base,typed,p.info,choice s.key p.left p.middle p.right,?_⟩
  intro st cx h
  let command := F.stat_switch_3 plain s.key.code (p.term h)
  have raw : command.val = s.layout.term Loop.plain := by
    change op {} "stat_switch" [plain.val,s.key.code.val,(p.term h).val] = _
    rw [p.code h]
    exact node_eq r938 (three_ok plain_clean s.key.source.clean (p.source h).clean)
  have src : Source .t_stat command.val := by
    rw [raw]
    exact .node rfl (.group29 .stat_switch_3) r938 (.args Loop.plain_source
      (.args s.key.source (.args (p.source h) .noArgs)))
  rw [← raw]
  exact Switch.effect (cmd := command) src h.context
    (default_runs h s.key p.left p.middle p.right) (s.layout.legacy.finish.report h.state)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.DefaultCases
