import Test262AsyncPromiseIter

/-!
ECMA-262 (2025) §27.2.4. The observed lengths are the actual comparison
operands in the source. Diagnostic strings have no semantic weight.
The two builtins passed to then by Promise.any both have length one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseDispatch
inductive Owner where
  | native | custom
  deriving Repr, DecidableEq, Lean.ToExpr

inductive SourceValue where
  | numeral (value : Nat)
  | resolved
  | rejected (value : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Setup where
  | numbered (subclass : Bool) (values : List Nat)
  | getter (reasons : List Nat)
  | resolveProbe (item arity : Nat)
  | forEach (count : Nat)
  | thenProbe (first second : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Setup.values : Setup → List SourceValue
  | .numbered _ xs => xs.map SourceValue.numeral
  | .getter xs => xs.map SourceValue.rejected
  | .resolveProbe n _ => [.numeral n]
  | .forEach count => List.replicate count .resolved
  | .thenProbe _ _ => [.resolved]

inductive Target where
  | direct | explicit (receiver : Owner)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Check where
  | gets (n : Nat)
  | calls (n : Nat)
  | base (n : Nat)
  | subclass (n : Nat)
  | errors (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Route where
  | fulfilled | aggregate | inlineReport
  deriving Repr, DecidableEq, Lean.ToExpr

structure File where
  operation : AsyncPromiseIter.Op
  setup : Setup
  target : Target
  route : Route
  checks : List Check
  deriving Repr, DecidableEq, Lean.ToExpr

structure Counts where
  gets : Nat := 0
  base : Nat := 0
  subclass : Nat := 0
  thenCalls : Nat := 0
  deriving Repr, DecidableEq

inductive Argument where
  | numeral (value : Nat)
  | promise (id : Nat)
  deriving Repr, DecidableEq

inductive Handler where
  | resolve | reject | allElement | settledYes | settledNo | anyReject
  deriving Repr, DecidableEq

def handlers : AsyncPromiseIter.Op → List Handler
  | .all => [.allElement,.reject]
  | .allSettled => [.settledYes,.settledNo]
  | .any => [.resolve,.anyReject]
  | .race => [.resolve,.reject]

def Handler.typeOf (_ : Handler) := "function"
def Handler.arity (_ : Handler) : Nat := 1

theorem any_handlers : handlers .any = [.resolve,.anyReject] ∧
    Handler.resolve.typeOf = "function" ∧ Handler.resolve.arity = 1 ∧
    Handler.anyReject.typeOf = "function" ∧ Handler.anyReject.arity = 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def isThenCount : Setup → Bool
  | .forEach _ | .thenProbe _ _ => true
  | _ => false

def Counts.read (c : Counts) (setup : Setup) : Nat :=
  if isThenCount setup then c.thenCalls else c.base

def Check.holds (setup : Setup) (c : Counts) (errors : Option Nat) : Check → Bool
  | .gets n => c.gets == n
  | .calls n => c.read setup == n
  | .base n => c.base == n
  | .subclass n => c.subclass == n
  | .errors n => errors == some n

def holdsAll (setup : Setup) (c : Counts) (errors : Option Nat) : List Check → Bool
  | [] => true
  | x::xs => x.holds setup c errors && holdsAll setup c errors xs

theorem holds_iff (setup : Setup) (c : Counts) (errors : Option Nat) (xs : List Check) :
    holdsAll setup c errors xs = true ↔ ∀ x ∈ xs, x.holds setup c errors = true := by
  induction xs with
  | nil => exact ⟨fun _ _ x => (nomatch x),fun _ => rfl⟩
  | cons x xs ih =>
    rw [holdsAll,Bool.and_eq_true]
    constructor
    · rintro ⟨head,tail⟩ y hit
      cases hit with
      | head => exact head
      | tail _ h => exact ih.mp tail _ h
    · intro all
      exact ⟨all _ (.head _),ih.mpr fun _ h => all _ (.tail _ h)⟩

end JsProof.Test262.AsyncPromiseDispatch
