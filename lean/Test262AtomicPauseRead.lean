import Test262AtomicPauseHint

/-!
Separate the no-helper call and isConstructor.js cases. Invocation is independent of support for hardware signaling. NewTarget validation fails in the same realm before issuing a hint.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicPause
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Constructors (Attempt Path Statement Callable Constructible Binds EvaluateNew HelperReturns)
open Values (Datum)

open AsyncFromSync (take textToken tight)
abbrev lex := AtomicAccess.lex

inductive Profile where
  | call | constructor
  deriving Lean.ToExpr, Repr, DecidableEq

structure Program where
  profile : Profile
  message : Text
  deriving Lean.ToExpr, Repr

def pause := take [.word "Atomics",.dot,.word "pause"]

def readProgram : Read Program := fun ts => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  match t with
  | ⟨.word "isConstructor",_⟩::rest =>
    let t ← pause (← take [.lp] rest)
    let (message,t) ← textToken (← take [.rp,.comma,.word "false",.comma] t)
    let t ← take [.rp,.semi,.word "assert",.dot,.word "throws",.lp] t
    let t ← take [.word "TypeError",.comma,.lp,.rp] t
    let t ← pause (← take [.arrow,.lc,.word "new"] (← tight t))
    pure (⟨.constructor,message⟩,← take [.lp,.rp,.semi,.rc,.rp,.semi] t)
  | _ =>
    let t ← take [.lp,.rp,.comma,.word "undefined",.comma] (← pause t)
    let (message,t) ← textToken t
    pure (⟨.call,message⟩,← take [.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

def run (_strict : Bool) (p : Program) : Option Nat :=
  match p.profile with
  | .call => do
    let _ ← Constructors.lookup (library "Atomics") memberPath.names
    pure 1
  | .constructor =>
    if Constructors.check library (statements p.message) then some 2 else none

inductive Runs (_strict : Bool) (p : Program) : Nat → Prop where
  | call : p.profile = .call → Binds (library "Atomics") memberPath.names entry →
      (∀ (S H : Type) (f : Option (H → H)) (w : World S H),
        ∃ v t, Paused f w v t ∧ t.state = w.state ∧ Harness.Returns (some true) v .undef) →
      Runs _strict p 1
  | reject : p.profile = .constructor → Constructors.Completes library (statements p.message) →
      (∀ now start, EvaluateNew (library "Atomics") now attempt start .typeError start) →
      Runs _strict p 2

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  constructor
  · intro ok
    cases h : p.profile <;> rw [run,h] at ok
    · cases ok
      refine .call h bound ?_
      intro S H f w
      cases f with
      | none => exact ⟨_,_,.unsupported,rfl,.sameValue ((Harness.same_iff _ _).mpr rfl)⟩
      | some f => exact ⟨_,_,.supported,rfl,.sameValue ((Harness.same_iff _ _).mpr rfl)⟩
    · cases ok; exact .reject h (completes _) rejected
  · intro ok
    cases ok with
    | call h _ _ => rw [run,h]; rfl
    | reject h _ _ => rw [run,h]; rfl

end JsProof.Test262.AtomicPause
