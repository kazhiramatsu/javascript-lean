import Test262AsyncReturnedClass
import Test262AsyncReturnedFrame

/-!
A private wrapper always passes x as a single argument, even after receiving zero arguments. A bound call prepends no values. Hidden methods have a distinct activation from their forwarding wrapper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open Values

inductive Seed where
  | denied
  | selected (relay : Bool) (function : Closure)
  deriving Repr

structure Client where
  seed : Seed
  expected : Datum
  count : Datum
  deriving Repr

def Program.makeFrame (p : Program) (v : Datum) : Frame :=
  if p.head.hidden then ⟨1,[v],none⟩
  else ⟨0,if p.argument.isSome then [v] else [],none⟩

def Program.factory (p : Program) : Option Client := do
  let seed ← match ← p.head.dispatch p.bound p.arg with
    | .normal v => some (Seed.selected p.head.hidden ⟨p.code,p.makeFrame v⟩)
    | .typeError => some Seed.denied
    | .throwValue _ => none
  return ⟨seed,p.expected,p.count⟩

def Program.closure (p : Program) : Closure := ⟨p.code,p.makeFrame p.arg⟩

def Program.selected (p : Program) : Client :=
  let seed := if p.head.allowed p.bound then Seed.selected p.head.hidden p.closure else .denied
  ⟨seed,p.expected,p.count⟩

theorem Program.created (p : Program) : p.factory = some p.selected := by
  unfold factory selected
  rw [Head.dispatched]
  cases p.head.allowed p.bound <;> rfl

theorem Program.retained (p : Program) :
    p.closure.parent.x = p.arg ∧ p.closure.parent.newTarget = none ∧
      p.closure.parent.supplied.length = (if p.head.hidden || p.argument.isSome then 1 else 0) := by
  unfold closure makeFrame
  cases p.head.hidden <;> cases h : p.argument <;> unfold arg <;> rw [h] <;>
    exact ⟨rfl,rfl,rfl⟩

theorem Program.returned (p : Program) :
    p.closure.invoke = .scalar (p.code.result p.arg) := by
  rw [p.closure.outcome p.retained.2.1,p.retained.1]
  rfl

def Seed.hidden : Seed → Bool
  | .selected wrapped _ => wrapped
  | .denied => false

def Seed.implementation : Seed → Option Closure
  | .selected _ f => some f
  | .denied => none

def Seed.firstId (seed : Seed) : Nat := if seed.hidden then 2 else 1

def Seed.time : Seed → Nat
  | .denied => 3
  | .selected wrapped _ => if wrapped then 7 else 5

end JsProof.Test262.AsyncReturned
