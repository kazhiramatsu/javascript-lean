import JPreservationBridgeMutableTree
import JPreservationForFlip

/-!
The variable is looked up at the start of each round. On the true path
the body may leave an ordinary or continue completion with a value.
The update assigns false and the second read stops the loop.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}

theorem Counter.more (p : Counter) : Loop.ordinary p.body.mark.result = true ∨
    Loop.skip plain.val p.body.mark.result = true := by
  rw [Mark.result,Mark.completion]
  cases h : p.body.mark.mode with
  | ordinary => exact .inl rfl
  | more => exact .inr rfl
  | stop => exact False.elim (p.progress h)

def Counter.block (p : Counter) (h : Start cfg mid cx) :=
  F.stat_block_1 (p.body.body h)

theorem Counter.block_code (p : Counter) (h : Start cfg mid cx) :
    (p.block h).val = Sequence.block p.body.terms :=
  Sequence.block_code (code := p.body.body h) rfl (p.body.block h).syntaxOK

theorem Counter.block_source (p : Counter) (h : Start cfg mid cx) :
    Source .t_stat (p.block h).val := by
  rw [p.block_code h]
  exact Sequence.block_source (p.body.block h).syntaxOK

theorem Counter.rounds (p : Counter) (h : Start cfg mid cx)
    (action : ForLoop.Flip cfg st cx p.label p.enter mid post) :
    Exact cfg mid cx (F.stat_for_2_5 plain F.resvalue_empty_0 (F.Some_1 p.lookupKey)
      p.updateTree (p.block h)) (p.finish.out post action.final) := by
  have clean := (p.block_source h).clean
  have first := action.setup.test h.bridge
  have report := p.finish.regular action.final p.normal
  have options : p.enter = false ∨ p.enter = true := by cases p.enter <;> simp
  rcases options with eq | eq
  · rw [eq] at first
    have same := action.skip eq
    subst post
    have empty : p.finish.hold mid action.final = F.resvalue_empty_0 := by
      apply Subtype.ext
      change slot p.finish.value = _
      rw [finish,eq,Switch.empty_val]
      rfl
    rw [empty] at report
    exact ForLoop.off plain_clean p.update_source.clean clean first report
  · rw [eq] at first
    have reset := action.reset eq
    have update : p.updateTree = F.Some_1 reset.assignment.expr := by
      rw [updateTree,eq]
      rfl
    have change : (p.finish.hold post action.final).val =
        Loop.update F.resvalue_empty_0.val p.body.mark.result := by
      rw [Switch.empty_val]
      change slot p.finish.value = _
      rw [finish,ite_eq_left eq]
      exact (Posted.remember p.body.mark.mode.exit p.body.mark.value).symm
    have nil : F.resvalue_empty_0.val.ok = true := by
      rw [Switch.empty_val]
      exact (blank.regular h.state rfl).value.clean h.state
    have tail := ForLoop.off (test := p.lookupKey) (p := p.block h) plain_clean
      p.update_source.clean clean (reset.test h.bridge) report
    rw [update] at tail ⊢
    exact ForLoop.prepend (test := p.lookupKey) plain_clean nil (p.finish.clean action.final)
      clean first (p.body.exact h) (p.body.mark.report h.state) change p.more reset.assignment tail

theorem Counter.exact (p : Counter) (h : Start cfg mid cx)
    (action : ForLoop.Flip cfg st cx p.label p.enter mid post) :
    Exact cfg st cx (p.command plain (p.block h)) (p.finish.out post action.final) := by
  have key := ForLoop.some_clean (e := p.lookupKey) (Local.identifier_source p.named).clean
  have ready := p.update_source.clean
  have clean := (p.block_source h).clean
  unfold command
  split
  · exact ForLoop.declarations plain_clean key ready clean action.setup.declarations (p.rounds h action)
  · exact ForLoop.start_expr plain_clean key ready clean action.setup.assignment (p.rounds h action)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
