import Test262ComputedLex
import Test262RealmNames

/-!
Computed property names whose evaluation or conversion completes abruptly.
This profile shares the ordinary object heap, the Test262 error constructor,
and the computed-property lexer with the synchronous class profiles.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.KeyAbrupt
open Values Objects

abbrev Tokens := WithComputed.Tokens
abbrev lexAll := WithComputed.lexAll
abbrev JSVal := Objects.Value

theorem splitBind {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v := by
  cases m with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩

-- The pinned realm has no other lowercase names. Class-local bindings
-- are single uppercase identifiers. A named callback is checked separately.
def lowerName (x : String) : Bool :=
  Realm.available x && ((bytes x).head?.any (fun c => 'a' ≤ c && c ≤ 'z') &&
    (bytes x).all (fun c => c != '$'))

theorem excludes_harness {x} (allowed : lowerName x = true) :
    Realm.names.contains x = false := by
  rw [lowerName,Bool.and_eq_true] at allowed
  exact Realm.unreserved allowed.1

inductive Method where
  | exotic | toString | valueOf
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.key : Method → Key
  | .exotic => .symbol 0
  | .toString => .string ((bytes "toString").map Char.toNat)
  | .valueOf => .string ((bytes "valueOf").map Char.toNat)

inductive Body where
  | raising | returningObject | returningNumber (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Member where
  | undef | null | number (n : Nat) | object | function (body : Body)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Binding where
  | variable (name : String) (body : Body)
  | object (name : String) (nullProto : Bool) (properties : List (Method × Member))
  deriving Repr, DecidableEq, Lean.ToExpr

def Binding.name : Binding → String
  | .variable x _ | .object x .. => x

structure Term where
  name : String
  call : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Owner where
  | declaration (name : String)
  | anonymous
  | assigned (name : String)
  | object
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Element where
  | getter
  | setter (parameter : String)
  | field (initializer : Option Term)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Definition where
  owner : Owner
  isStatic : Bool
  term : Term
  element : Element
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expected where
  | reference | typeError | harness
  deriving Repr, DecidableEq, Lean.ToExpr

structure Assertion where
  definition : Definition
  expected : Expected
  message : Option Text
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  setup : Option Binding
  callback : Option String
  assertions : List Assertion
  deriving Repr, DecidableEq, Lean.ToExpr
end JsProof.Test262.Classes.KeyAbrupt
