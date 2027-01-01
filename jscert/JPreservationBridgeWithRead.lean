import JPreservationBridgeWithModern

/-! Invert both the modern AST and the token list, checking the
    skipped tail as well as the selected transfer. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.WithScopes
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
open Statements (Component Grammar)
open JsProof.Test262.Completions.Flow (evaluation_grows)

def interrupted : (xs : List Statement) → Option (Image Breakout.items xs)
  | .withEmpty (.block entries) :: suffix => do
    let go ← Posted.transferBlock entries
    let tail ← arm suffix
    return ⟨⟨[],go.val.1,go.val.2,tail.val⟩,by
      (conv => lhs; rw [go.property,tail.property]); rfl⟩
  | .value v :: xs => do
    let a ← constant v
    let rest ← interrupted xs
    return ⟨{rest.val with front := a.val :: rest.val.front},by
      (conv => lhs; rw [a.property,rest.property]); rfl⟩
  | _ => none

def read : (s : Statement) → Option (Image (fun p : Body => p.component.statement) s)
  | .withEmpty x => do
    let p ← braced x
    return ⟨.plain p.val,by (conv => lhs; rw [p.property]); rfl⟩
  | .once [] (.block xs) => do
    let b ← interrupted xs
    return ⟨.once b.val,by (conv => lhs; rw [b.property]); rfl⟩
  | _ => none

def grammar : Grammar Body := ⟨Body.component,read⟩

def complete := Stateful.fragment grammar true (fun _ => post)

def allAgreement := complete.classify

theorem complete_sound (bridge : Projects (Execution.Derives cfg)) :
    Stateful.Sound true complete cfg :=
  Stateful.sound (g := grammar) bridge (fun strict x => x.law bridge strict)

theorem strict_rejected (a : Assertion) : allAgreement true a = none := by
  have no : Stateful.decode grammar true true a.text = none := by
    unfold Stateful.decode
    cases Completions.nested a.text with
    | none => rfl
    | some ts =>
      have denied : Completions.Flow.read true true ts = none := by
        unfold Completions.Flow.read
        cases Completions.Flow.hasWith ts <;> rfl
      simp only [Option.bind_eq_bind, Option.bind_some, denied, Option.bind_none]
  unfold allAgreement complete Stateful.fragment
  simp only [no,Option.map_none]

end JsProof.JSCert.Typed.Invariant.Script.Comparison.WithScopes
