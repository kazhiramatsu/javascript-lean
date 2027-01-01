import JPreservationBridgePostInitial
import JPreservationBridgePostModern
import JPreservationBridgePostRead

/-!
A comparison can be decided by slot presence alone. A direct jump
can inherit a value from the enclosing block. A jump inside an if
uses only the chosen arm in Edition 16. ES5 may retain a prefix value
from the block or from the entire statement list.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Posted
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

def Body.explicitValue : Body → Option Scalar
  | .normal a | .interrupt a (.direct _) _ => output a
  | .interrupt _ (.conditional _ a _) _ => output a

theorem Body.modern_value (b : Body) : b.modern.getD .undef = b.explicitValue.getD .undef := by
  cases b with
  | normal => rfl
  | interrupt a j t => cases j <;> rfl

theorem Body.last_value (b : Body) {x : Scalar} (ok : b.explicitValue = some x) :
    b.old = some x := by
  cases b with
  | normal => exact ok
  | interrupt a j t =>
    cases j with
    | direct => exact ok
    | conditional side inner jump =>
      change output inner = some x at ok
      change (output inner).or (output a) = _
      rw [ok]
      rfl

theorem Body.no_undefined (b : Body) {x : Scalar} (ok : b.old = some x) : x.datum ≠ .undef := by
  cases b with
  | normal a => exact output_defined a ok
  | interrupt a j t =>
    cases j with
    | direct => exact output_defined a ok
    | conditional side inner jump =>
      change (output inner).or (output a) = _ at ok
      cases h : output inner with
      | none => rw [h] at ok; exact output_defined a ok
      | some y => rw [h] at ok; cases ok; exact output_defined inner h

def Trial.same (p : Trial) := p.body.explicitValue.isSome || !p.old.isSome

theorem Trial.criterion (p : Trial) :
    (p.old.getD .undef).datum = p.modern.datum ↔ p.same = true := by
  rw [modern,Body.modern_value,same]
  cases h : p.body.explicitValue with
  | some x =>
    have prev : p.old = some x := by rw [old,p.body.last_value h]; rfl
    rw [prev]
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  | none =>
    cases prev : p.old with
    | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | some x =>
      have neq : x.datum ≠ .undef := by
        rw [old] at prev
        cases before : p.body.old with
        | some _ => rw [before] at prev; cases prev; exact p.body.no_undefined before
        | none => rw [before] at prev; exact output_defined p.prior prev
      exact ⟨fun bad => (neq bad).elim,fun bad => by cases bad⟩

theorem Trial.agrees_eq (p : Trial) : p.agrees = p.same :=
  Bool.eq_iff_iff.mpr ((decide_eq_true_iff).trans p.criterion)

theorem Trial.compare (p : Trial) (bridge : Projects (Execution.Derives cfg))
    {file : Prog} {o : Out} {strict : Bool} {d r : Nat}
    {s u : Completions.State} {c : Completions.Completion}
    (same : file.val = p.program strict)
    (old : Execution.Derives cfg (.javascript file o))
    (current : p.flow.run d r s = some (c,u)) :
    u = p.after s ∧ o.val.atN 0 = F.state_initial_0.val ∧
      (observe (o.val.atN 1) = scalar c.asValue ↔ p.same = true) := by
  obtain ⟨rfl,after⟩ := p.modern_result current
  rw [(p.legacy_iff bridge same).mp old]
  refine ⟨after,rfl,?_⟩
  change observe (encode ⟨.normal,p.old⟩) = scalar p.modern ↔ _
  rw [observed,same_scalar]
  exact p.criterion

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Posted
