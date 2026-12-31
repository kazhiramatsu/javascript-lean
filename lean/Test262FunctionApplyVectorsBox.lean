import Test262FunctionApplyVectorsRead

/-! State changes between applications are visible to both phases. The apply intrinsic sees nullish inputs rather than spreading them as call arguments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionApplyVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)

open FunctionThis (Family)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)
open FunctionCallVectors (same)
open FunctionDispatch.Effects (applyWith returned_iff Failed failed_iff)
open FunctionCallVectors (primitive sameStart message startFunction count catchLoop family opening)

structure Saved where
  value : V := .undef
  kind : Option Family := none

def expected (q : Scope) (s : Saved) (boxed strict : Bool) : Option FunctionCallVectors.Probe := do
  if boxed then return ⟨some (← s.kind),s.value,.count q.boxed⟩
  return ⟨none,s.value,.count (if strict then q.strict else q.loose)⟩

def run (q : Scope) (boxed : Bool) : List Action → Saved → Option Saved
  | [],s => some s
  | .save v::as,s => run q boxed as {s with value := v}
  | .setBox k::as,s => run q boxed as {s with kind := some k}
  | .call strict arg array::as,s => do
    let p ← expected q s boxed strict
    guard (FunctionCallVectors.performs strict p arg (.apply array))
    run q boxed as s

inductive Runs (q : Scope) (boxed : Bool) : List Action → Saved → Saved → Prop where
  | done : Runs q boxed [] s s
  | save : Runs q boxed as {s with value := v} t → Runs q boxed (.save v::as) s t
  | setBox : Runs q boxed as {s with kind := some k} t → Runs q boxed (.setBox k::as) s t
  | call : expected q s boxed strict = some p →
      FunctionCallVectors.Performed strict p arg (.apply array) → Runs q boxed as s t →
      Runs q boxed (.call strict arg array::as) s t

theorem run_sound {q boxed as s t} (ok : run q boxed as s = some t) : Runs q boxed as s t := by
  induction as generalizing s with
  | nil => cases ok; exact .done
  | cons a tail ih =>
    cases a with
    | save => exact .save (ih ok)
    | setBox => exact .setBox (ih ok)
    | call =>
      rw [run] at ok
      obtain ⟨p,get,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨called,more⟩ := DescriptorScripts.guard_then.mp rest
      exact .call get (FunctionCallVectors.performed called) (ih more)

def prefixCheck (q : Scope) := do
  let s ← run q false q.phase1 {}
  run q true q.phase2 s

def CallsPassed (q : Scope) :=
  ∃ s t, Runs q false q.phase1 {} s ∧ Runs q true q.phase2 s t

theorem calls {q t} (ok : prefixCheck q = some t) : CallsPassed q := by
  obtain ⟨s,first,last⟩ := Assign.bind_some_iff.mp ok
  exact ⟨s,t,run_sound first,run_sound last⟩

end JsProof.Test262.FunctionApplyVectors
