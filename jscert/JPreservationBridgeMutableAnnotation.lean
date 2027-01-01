import JPreservationBridgeMutableTree

/-!
Both positions for var produce exactly one declaration after the real
add_infos_prog and prog_vardecl traversals. No variable names are
supplied to the binding-instantiation rules by the observer.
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

theorem Counter.term_info (p : Counter) (mode : Bool) :
    annotate (flag mode) [] (p.term nilV) = p.term Loop.plain ∧
      collectVars (p.term Loop.plain) = (if p.inside then [p.key] else []) := by
  obtain ⟨same,no⟩ := p.body.info mode
  simp [ls,annotate,collectVars,flag] at same no
  cases declaration : p.inside <;> cases update : p.enter <;>
    simp [term,declaration,change,update,ForLoop.store,Local.assign,Local.identifier,
      Local.initializedList,Local.initialized,ForLoop.boolean,Series.expr,Counter.key,
      Sequence.block,Loop.plain,nilV,ls,emptyLab,atom,absent,pair,units,present,
      annotate,collectVars,same,flag,T.atN,T.args] <;> exact no

theorem Counter.info (p : Counter) (mode : Bool) :
    Series.adjust mode p.raw = p.code ∧ collectVars (Series.top mode p.code) = [p.key] := by
  obtain ⟨code,vars⟩ := p.term_info mode
  obtain ⟨prior,empty⟩ := Series.literal_info mode p.prior.literal
  have plain : collectVars (flag mode) = [] := by simp [collectVars,flag]
  cases h : p.inside <;>
    simp [h] at vars <;>
    simp [Series.adjust,raw,Counter.code,items,h,Series.evaluate,Series.expr,Series.top,
      program,Series.items,element,ls,bare,Local.bare,pair,absent,atom,plain,Counter.key,
      units,annotate,collectVars,T.atN,T.args,prior,empty,code,vars]

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
