import Test262AsyncPromise

/-!
An async Script passes an ordinary value or a custom synchronous iterator to
a native Promise combinator. The two parsed reactions either check actual
effects and values or immediately notify the host of failure. The final
success and rejection listeners are both the host binding $DONE.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseIter
open Values

inductive Op where
  | all | allSettled | any | race
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Scalar where
  | undef | null | flag (b : Bool) | natural (n : Nat)
  | symbol | text (units : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Failure where
  | typeError | emptyAggregate | saved | fresh
  deriving Repr, DecidableEq, Lean.ToExpr

/-- The value getter following a throwing done getter can itself have
a visible effect. An empty getter returns undefined. -/
inductive Guarded where
  | empty | throwFresh | failHost
  deriving Repr, DecidableEq, Lean.ToExpr

/-- A custom next method, or a result whose first access is abrupt.
Boolean flags represent individual callCount increments in the source. -/
inductive Next where
  | throws
  | badDone (value : Guarded)
  | badValue (count : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Custom where
  enter : Bool
  advance : Bool
  next : Next
  hasReturn : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Subject where
  | scalar (v : Scalar)
  | emptyArray
  | errorObject
  | property (v : Scalar)
  | method (count : Bool) (result : Scalar)
  | getter (saved : Bool)
  | iterator (it : Custom)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive ClassName where
  | typeError | aggregateError | testError
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Test where
  | instanceOf (saved : Bool) (name : ClassName)
  | prototype (name : ClassName)
  | identity
  | errorsLength (expected : Nat)
  | length (expected : Nat)
  | text (expected : Text)
  | calls (expected : Nat)
  | returns (expected : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Listener where
  | failHost
  | verify (first : Test) (rest : List Test)
  deriving Repr, DecidableEq, Lean.ToExpr

structure File where
  op : Op
  input : Subject
  fulfilled : Listener
  rejected : Listener
  catches : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

theorem bindSome {α β : Type} {m : Option α} {f : α → Option β} {b : β}
    (eq : (m >>= f) = some b) : ∃ x, m = some x ∧ f x = some b := by
  cases m with
  | none => cases eq
  | some x => exact ⟨x,rfl,eq⟩

theorem guardSome {α : Type} {condition : Bool} {f : Unit → Option α} {a : α}
    (eq : (guard condition >>= f) = some a) : condition = true ∧ f () = some a := by
  cases condition with
  | false => cases eq
  | true => exact ⟨rfl,eq⟩

end JsProof.Test262.AsyncPromiseIter
