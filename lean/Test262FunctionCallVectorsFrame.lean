import Test262FunctionCallVectorsCalls

/-! The binding for the receiver is independent of the saved argument array. A missing actual first argument becomes undefined. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionCallVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open DescriptorScripts (Store)
open FunctionThis (Family ctor target)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

structure Saved where
  receiver : V := .undef
  kind : Option Family := none
  entries : Option (List V) := none

structure Scope where
  strict : Bool
  count : Option Nat

def probe (g : Scope) (s : Saved) : Option Probe := do
  match g.count with
  | some n => return ⟨none,if g.strict then s.receiver else top,.count n⟩
  | none =>
    let xs ← s.entries
    if g.strict then return ⟨none,s.receiver,.compare xs⟩
    return ⟨some (← s.kind),s.receiver,.compare xs⟩

def run (g : Scope) : List Action → Saved → Option Saved
  | [],s => some s
  | .receiver v :: tail,s => run g tail {s with receiver := v}
  | .constructorVar k :: tail,s => run g tail {s with kind := some k}
  | .list vs :: tail,s => run g tail {s with entries := some vs}
  | .invoke xs :: tail,s => do
    let p ← probe g s
    let (arg,items) := firstRest xs
    guard (performs g.strict p arg (.call items))
    run g tail s

inductive Runs (g : Scope) : List Action → Saved → Saved → Prop where
  | done : Runs g [] s s
  | receiver : Runs g tail {s with receiver := v} t → Runs g (.receiver v :: tail) s t
  | constructorVar : Runs g tail {s with kind := some k} t → Runs g (.constructorVar k :: tail) s t
  | list : Runs g tail {s with entries := some vs} t → Runs g (.list vs :: tail) s t
  | invoke : probe g s = some p →
      Performed g.strict p (firstRest xs).1 (.call (firstRest xs).2) →
      Runs g tail s t → Runs g (.invoke xs :: tail) s t

theorem executed {g as s t} (ok : run g as s = some t) : Runs g as s t := by
  induction as generalizing s with
  | nil => cases ok; exact .done
  | cons a tail ih =>
    cases a with
    | receiver => exact .receiver (ih ok)
    | constructorVar => exact .constructorVar (ih ok)
    | list => exact .list (ih ok)
    | invoke xs =>
      rw [run] at ok
      obtain ⟨p,found,more⟩ := Assign.bind_some_iff.mp ok
      refine .invoke found ?_ ?_
      · cases e : firstRest xs with
        | mk arg vs =>
          rw [e] at more
          exact performed (DescriptorScripts.guard_then.mp more).1
      · cases e : firstRest xs with
        | mk arg vs =>
          rw [e] at more
          exact ih (DescriptorScripts.guard_then.mp more).2

end JsProof.Test262.FunctionCallVectors
