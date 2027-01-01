import JPreservationBridgeTriedRun
import JPreservationBridgePostInitial

/-!
Check the full annotation and var-collection passes. The catch parameter
is a separate lexical binding and must not occur in the var list.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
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


open Posted (Jump)
open Total.Heap
variable {n : Nat}

theorem Route.info (r : Route) (again mode : Bool) :
    Posted.Prepared mode (r.ast again) := by
  obtain ⟨jumped,none⟩ := (jump again).branch_info [] mode
  obtain ⟨blank,no⟩ := block_info [] mode
  cases r with
  | cleanup =>
    simp [Posted.Prepared,ast,Control.protect,atom,present,absent,annotate,
      collectVars,jumped,none,blank,no]
  | handler r k =>
    obtain ⟨same,nothing⟩ := Series.literal_info mode r.literal
    obtain ⟨u,name,_⟩ := k.valid
    simp [Posted.Prepared,ast,Catch.recover,Catch.arm,name,present,pair,units,absent,atom,
      Series.raise,Series.expr,Sequence.block,ls,annotate,collectVars,same,nothing,jumped,none]
  | both r k =>
    obtain ⟨same,nothing⟩ := Series.literal_info mode r.literal
    obtain ⟨u,name,_⟩ := k.valid
    simp [Posted.Prepared,ast,Catch.recover,Catch.arm,name,present,pair,units,
      Series.raise,Series.expr,Sequence.block,ls,annotate,collectVars,same,nothing,jumped,none,
      blank,no]

theorem Program.body_info (p : Program) (mode : Bool) :
    Posted.Prepared mode p.body := by
  obtain ⟨jumped,none⟩ := p.route.info p.again mode
  obtain ⟨prior,empty⟩ := Series.literal_info mode p.prior.literal
  unfold flag at jumped prior
  simp [Posted.Prepared,body,branch,Branch.branch,Local.identifier,Program.key,units,absent,atom,
    Sequence.block,Series.evaluate,Series.expr,ls,annotate,collectVars,jumped,none,prior,empty,flag]

theorem Program.term_info (p : Program) (mode : Bool) :
    annotate (flag mode) [] (Numeric.rounds p.key nilV p.body) =
      Numeric.rounds p.key Loop.plain p.body ∧
    collectVars (Numeric.rounds p.key Loop.plain p.body) = [p.key] := by
  obtain ⟨same,no⟩ := p.body_info mode
  unfold flag at same
  simp [Numeric.rounds,Local.initializedList,Local.initialized,Numeric.literal,
    Numeric.comparisonGuard,Numeric.combine,Numeric.Opcode.raw,Numeric.Opcode.name,
    Numeric.increment,Numeric.unary,Numeric.updateOp,Numeric.updateName,Local.identifier,
    Series.expr,Program.key,units,Loop.plain,nilV,ls,emptyLab,atom,present,pair,num,
    annotate,collectVars,T.atN,T.args,same,no,flag]

theorem Program.info (p : Program) (mode : Bool) :
    Series.adjust mode p.raw = p.code ∧ collectVars (Series.top mode p.code) = [p.key] := by
  obtain ⟨same,no⟩ := p.term_info mode
  have plain : collectVars (flag mode) = [] := by simp [collectVars,flag]
  simp [Series.adjust,raw,Program.code,items,Series.top,program,Series.items,element,ls,
    plain,collectVars,same,no]

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
