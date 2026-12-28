import Test262TemplateCacheLoopPush

/-!
The loops have the syntax for (let i = 0; i < 2; i++). The closure of
the normal iteration rules determines the exact number of body executions,
even when the body allocates functions, arrays or complete eval contexts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateCacheLoop
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (Code Env Arg closure allocated invoke Called invoke_iff)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)

def twice (step : Nat → State → Option A) (after : A → State) (w : State) :
    Option (A × A) := do
  let a ← step 0 w
  let b ← step 1 (after a)
  pure (a,b)

/-- The body sees a fresh iteration value. The next cell is initialized
from that value before the postfix update. Neither accepted body assigns
to the loop variable. Results record each body observation. -/
inductive Iterates (step : Nat → State → A → Prop) (after : A → State) :
    Nat → State → List A → State → Prop where
  | stopped : (Number.ofNat n).lt (Number.ofNat 2) = false → Iterates step after n w [] w
  | more : (Number.ofNat n).lt (Number.ofNat 2) = true → step n w a →
      Compound.ArithmeticNumber.sum (.ofNat n) (.ofNat 1) = some (.ofNat (n+1)) →
      Iterates step after (n+1) (after a) rest endState →
      Iterates step after n w (a::rest) endState

theorem bounds :
    (Number.ofNat 0).lt (Number.ofNat 2) = true ∧
    (Number.ofNat 1).lt (Number.ofNat 2) = true ∧
    (Number.ofNat 2).lt (Number.ofNat 2) = false := by decide +kernel

theorem counted :
    Compound.ArithmeticNumber.sum (.ofNat 0) (.ofNat 1) = some (.ofNat 1) ∧
    Compound.ArithmeticNumber.sum (.ofNat 1) (.ofNat 1) = some (.ofNat 2) := by decide +kernel

theorem twice_iff {step : Nat → State → Option A} {after : A → State} :
    twice step after w = some (a,b) ↔
      step 0 w = some a ∧ step 1 (after a) = some b := by
  constructor
  · intro ok
    obtain ⟨_,first,ok⟩ := unpack ok
    obtain ⟨_,second,ok⟩ := unpack ok
    cases ok
    exact ⟨first,second⟩
  · rintro ⟨first,second⟩
    exact repack first (repack second rfl)

theorem two_runs {step : Nat → State → A → Prop} {after : A → State} :
    Iterates step after 0 w [a,b] (after b) ↔ step 0 w a ∧ step 1 (after a) b := by
  constructor
  · intro loop
    cases loop with
    | more _ first _ rest =>
      cases rest with
      | more _ second _ _ => exact ⟨first,second⟩
  · rintro ⟨first,second⟩
    exact .more bounds.1 first counted.1 (.more bounds.2.1 second counted.2 (.stopped bounds.2.2))

/-- The stop after exactly two iterations follows from Number comparison
and addition. A syntactic execution bound is not a success criterion. -/
theorem complete {step : Nat → State → A → Prop} {after : A → State}
    (loop : Iterates step after 0 w xs u) :
    ∃ a b, xs = [a,b] ∧ u = after b ∧ step 0 w a ∧ step 1 (after a) b := by
  cases loop with
  | stopped bad => rw [bounds.1] at bad; cases bad
  | more _ first _ rest =>
    cases rest with
    | stopped bad => rw [bounds.2.1] at bad; cases bad
    | more _ second _ tail =>
      cases tail with
      | stopped => exact ⟨_,_,rfl,rfl,first,second⟩
      | more bad => rw [bounds.2.2] at bad; cases bad

end JsProof.Test262.TemplateCacheLoop
