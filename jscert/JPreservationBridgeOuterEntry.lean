import JPreservationBridgeOuterEffect
import JPreservationBridgeOuterRun

/-! The raw program contains no inherited label lists. Verify the
    exact annotation traversal before using the JSCert execution. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Outer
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

theorem Nested.body_info (p : Nested) (strict : Bool) :
    annotate (flag strict) [] p.body = p.body ∧ collectVars p.body = [] := by
  obtain ⟨same,no⟩ := terms_info p.before strict
  obtain ⟨tail,later⟩ := terms_info p.after strict
  cases e : p.transfer <;>
    simp [body,e,jump,Sequence.block,name,Labeled.named,key,units,ls,
      annotate,collectVars,same,no,tail,later]

theorem Nested.annotated (p : Nested) (strict : Bool) :
    annotate (flag strict) [] (p.code nilV nilV) = p.code labels Loop.plain ∧
      collectVars (p.code labels Loop.plain) = [] := by
  obtain ⟨same,no⟩ := p.body_info strict
  unfold flag at same
  simp [code,post,pre,PostLoop.loop,Loop.loop,Sequence.block,Global.literal_shape,
    Labeled.wrap,labels,Loop.plain,nilV,ls,emptyLab,name,Labeled.named,key,units,
    annotate,collectVars,same,no,flag,atom]

theorem Nested.raw (p : Nested) (bridge : Projects (Execution.Derives cfg)) :
    Source .t_stat (p.code nilV nilV) ∧ Has .t_stat (p.code nilV nilV) := by
  have body := p.body_effect (st := F.state_initial_0) (cx := Global.entry false) bridge
    initial_typed_state (Global.entry_context false)
  have inn := raw_loop true body.source body.statement
  have items : Source (.seq .t_stat) (ls [p.pre nilV]) := .cons inn.source .nil
  have typed : Has (.seq .t_stat) (ls [p.pre nilV]) :=
    has_op (.group6 .sym47) (.cons inn.typed (.cons (@F.nil_0 .t_stat).property .nil))
      (Sequence.singleton_list inn.source.clean)
  have stmt : Has .t_stat (Sequence.block [p.pre nilV]) :=
    has_op (.group28 .stat_block_1) (.cons typed .nil) (node_eq r904 (single_ok items.clean))
  have outer := raw_loop false (Sequence.block_source items) stmt
  have src := PostLoop.source outer
  exact ⟨Labeled.wrap_source key_ok src,has_op (.group29 .stat_label_2)
    (.cons key_ok.typed (.cons (PostLoop.typed outer) .nil)) (Labeled.wrap_code key_ok src)⟩

theorem Nested.law (p : Nested) (bridge : Projects (Execution.Derives cfg)) :
    Law cfg p.component := by
  obtain ⟨src,typed⟩ := p.raw bridge
  refine ⟨src,typed,p.annotated,?_,?_⟩
  · intro st cx state env
    exact p.effect (st := st) (cx := cx) bridge state env
  · intro s
    exact Completions.Flow.evaluation_grows (by decide : 6 ≤ 23)
      (by decide : 1 ≤ 8) _ _ _ _ (p.named_run s)

def complete := Posted.complete.merge grammar.fragment
def allAgreement := complete.classify

theorem complete_sound (bridge : Projects (Execution.Derives cfg)) : complete.Sound cfg :=
  Fragment.Sound.merge (Posted.complete_sound bridge)
    (Statements.Grammar.sound (g := grammar) bridge (fun x => x.law bridge))

theorem prior_unchanged {strict : Bool} {a : Assertion} {b : Bool}
    (found : Posted.allAgreement strict a = some b) : allAgreement strict a = some b := by
  unfold Posted.allAgreement at found
  simp only [allAgreement,complete,Fragment.merge,found]

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Outer
