import JPreservationBridgeDefaultRead
import JPreservationForBody

/-!
A for loop with no initialization or update, a constant expression
as guard, and an arbitrary literal arm. A true test must hit an
unlabelled break. A false test permits an unreachable continue.
The grammar keeps the two semicolons and the exact statement list.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Counted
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

structure PlanFor where
  guard : Constant
  body : Segment
  exits : guard.value.test = true → body.mark.mode = .stop

def PlanFor.test (p : PlanFor) : Branch.Expr :=
  ⟨Series.expr p.guard.term,Series.expr_typed p.guard.literal⟩

def PlanFor.finish (p : PlanFor) : Mark :=
  if p.guard.value.test then ⟨.ordinary,p.body.mark.value,p.body.mark.safe⟩ else blank

def PlanFor.term (p : PlanFor) (labels : T) : T :=
  .node "stat_for" [labels,absent,present p.test.val,absent,Sequence.block p.body.terms]

def PlanFor.component (p : PlanFor) : Component where
  spelling := [.word "for",.lp,.semi,p.guard.token,.semi,.rp,.lc] ++ p.body.words ++ [.rc]
  trailingSemi := false
  statement := .loop .none (.literal p.guard.value) .none (.block p.body.items)
  raw := p.term nilV
  code := p.term Loop.plain
  old := p.finish.value
  modern := p.finish.value.getD .undef
  log := [.test p.guard.value.test]

def PlanFor.command (p : PlanFor) (h : Start cfg st cx) (labels : Switch.Labels) :=
  F.stat_for_5 labels F.None_0 (F.Some_1 p.test) F.None_0 (F.stat_block_1 (p.body.body h))

theorem PlanFor.test_source (p : PlanFor) : Source .t_expr p.test.val :=
  Series.expr_source p.guard.literal

theorem PlanFor.checked (p : PlanFor) (h : Start cfg st cx) :
    Branch.Test cfg st.val cx.val p.test.val st.val p.guard.value.test :=
  Branch.atomic_all (st := st) (cx := cx) (.literal p.guard.literal) h.state h.context h.bridge

theorem PlanFor.statement (p : PlanFor) (h : Start cfg st cx) {l : Switch.Labels}
    (hl : Source (.seq .t_label) l.val) :
    Source .t_stat (p.term l.val) ∧ (p.command h l).val = p.term l.val := by
  have active := (p.body.block h).syntaxOK
  have body := Sequence.block_source active
  have test := Source.some p.test_source
  have none := Source.none (a := .t_expr)
  constructor
  · exact .node rfl (.group29 .stat_for_5) r920
      (.args hl (.args none (.args test (.args none (.args body .noArgs)))))
  · change op {} "stat_for" [l.val,(@F.None_0 .t_expr).val,(F.Some_1 p.test).val,
      (@F.None_0 .t_expr).val,(F.stat_block_1 (p.body.body h)).val] = _
    rw [ForLoop.no_init,ForLoop.some_value p.test_source.clean,
      Sequence.block_code (code := p.body.body h) rfl active]
    exact node_eq r920 (Catch.five_ok hl.clean none.clean test.clean none.clean body.clean)

theorem PlanFor.raw (p : PlanFor) (bridge : Projects (Execution.Derives cfg)) :
    Source .t_stat p.component.raw ∧ Has .t_stat p.component.raw := by
  have h : Start cfg F.state_initial_0 (Global.entry false) :=
    ⟨bridge,initial_typed_state,Global.entry_context false⟩
  have init : (@F.nil_0 .t_label).val = nilV :=
    compute_eq (k := "nil") (xs := []) r321 rfl rfl
  let labs : Switch.Labels := ⟨nilV,init ▸ (@F.nil_0 .t_label).property⟩
  obtain ⟨src,term⟩ := p.statement h (l := labs) .nil
  have ty : Has .t_stat (p.term labs.val) := term ▸ (p.command h labs).property
  exact ⟨src,ty⟩

theorem PlanFor.info (p : PlanFor) (strict : Bool) :
    annotate (flag strict) [] p.component.raw = p.component.code ∧ collectVars p.component.code = [] := by
  obtain ⟨same,no⟩ := p.body.info strict
  obtain ⟨left,right⟩ := Series.literal_info strict p.guard.literal
  simp [ls,annotate,collectVars,flag] at same no
  unfold flag at left
  simp [component,term,test,Series.expr,Sequence.block,Loop.plain,nilV,ls,emptyLab,atom,absent,
    present,annotate,collectVars,same,left,right,flag]
  exact no

theorem PlanFor.normal (p : PlanFor) : p.finish.mode = .ordinary := by
  unfold finish
  split <;> rfl

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Counted
