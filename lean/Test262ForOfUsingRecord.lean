import Test262ForOfScopeAddress
import Test262AsyncPromise
import Test262Reaction

/-!
ECMA-262 draft of 23 December 2026, §§7.5 and 14.7.5.
Closed object literals have one own empty method keyed by the
corresponding well-known symbol. Only the directly supplied method
case is modeled, excluding fallback and non-callable properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Using
open JsProof.Objects (Key Object Descriptor)

inductive Hint where
  | sync | async
  deriving DecidableEq, Lean.ToExpr

def Hint.key : Hint → Key
  | .sync => .symbol 0
  | .async => .symbol 1

theorem separate : Hint.sync.key ≠ Hint.async.key := by decide

/-- Even indices following the root are resource objects. The next
odd index is that object's unique empty method. -/
def owner (x : Nat) := (x+1)*2
def method (x : Nat) := owner x + 1
def value (x : Nat) := Objects.Value.object (owner x)

theorem distinct_value {x y} (diff : x ≠ y) : value x ≠ value y := by
  intro eq
  have same : (x+1)*2 = (y+1)*2 := Objects.Value.object.inj eq
  exact diff (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) same))

def node (kind : Hint) (x : Nat) : Object :=
  { prototype := some 0
    properties := [(kind.key, .fresh (.object (method x)))] }

theorem ordinary (kind : Hint) (x : Nat) :
    (node kind x).own kind.key = some (.data (.object (method x)) true true true) := by
  cases kind <;> rfl

structure Record where
  hint : Hint
  receiver : Objects.Value
  function : Nat
  deriving DecidableEq, Lean.ToExpr

def record (kind : Hint) (x : Nat) : Record := ⟨kind,value x,method x⟩

def add (kind : Hint) (x : Nat) (o : Object) (stack : List Record) :
    Option (List Record) := do
  let some (.data (.object f) _ _ _) := o.own kind.key | none
  guard (f = method x)
  pure (stack ++ [⟨kind,value x,f⟩])

theorem added (kind x stack) :
    add kind x (node kind x) stack = some (stack ++ [record kind x]) := by
  rw [add,ordinary]
  dsimp only
  unfold guard
  rw [ite_eq_left (rfl : method x = method x)]
  rfl

inductive Result where
  | empty
  | fulfilled
  deriving DecidableEq

def returned : Hint → Result
  | .sync => .empty
  | .async => .fulfilled

def call (kind : Hint) (x : Nat) (r : Record) (args : List Objects.Value) :
    Option Result :=
  if r = record kind x ∧ args = [] then some (returned kind) else none

theorem call_iff {kind x r args result} :
    call kind x r args = some result ↔
      r = record kind x ∧ args = [] ∧ result = returned kind := by
  unfold call
  by_cases same : r = record kind x ∧ args = []
  · rw [ite_eq_left same]
    exact ⟨fun h => ⟨same.1,same.2,(Option.some.inj h).symm⟩,
      fun h => congrArg some h.2.2.symm⟩
  · rw [ite_eq_right same]
    exact ⟨(fun h => nomatch h),fun h => False.elim (same ⟨h.1,h.2.1⟩)⟩

end JsProof.Test262.ForOf.Using
