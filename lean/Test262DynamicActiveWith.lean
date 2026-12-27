import Test262DynamicActiveRealm

/-!
An object environment exposes the inherited then and constructor properties. The unscopables check precedes their reads. The identifiers assert and Promise resolve in the containing realm. A failed first assertion prevents a second comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicActive
open Intrinsic (realm key read)

structure Comparison where
  actual : Nat
  expected : Nat
  deriving Repr, DecidableEq

def Comparison.correct (c : Comparison) := c.actual == c.expected

def outside (name : String) : Bool :=
  match Objects.search realm 0 (key name) 4 with
  | some none => true
  | _ => false

def binding (name : String) : Option Nat := do
  let some _ ← Objects.search realm 0 (key name) 4 | none
  let (.normal (.primitive .undef),_) ← read realm 0 (.symbol 2) | none
  let (.normal (.object value),_) ← read realm 0 (key name) | none
  return value

def Target.reference : Target → Option Nat
  | .promise => some 4
  | .thenMethod => do
    let (.normal (.object proto),_) ← read realm 4 (key "prototype") | none
    let (.normal (.object method),_) ← read realm proto (key "then") | none
    return method

def withBindings (method ctor : Target) : Option (List Comparison) := do
  guard (outside "assert" && outside "Promise")
  let first := Comparison.mk (← binding "then") (← method.reference)
  if !first.correct then return [first]
  let second := Comparison.mk (← binding "constructor") (← ctor.reference)
  return [first,second]

def Form.tests : Form → Option (List Comparison)
  | .withRequest method ctor => withBindings method ctor
  | _ => some []

def Form.expected : Form → List Comparison
  | .withRequest .. => [⟨3,3⟩,⟨4,4⟩]
  | _ => []

def Form.correct : Form → Bool
  | .withRequest .thenMethod .promise => true
  | .withRequest .. => false
  | _ => true

theorem prototype_bindings : binding "then" = some 3 ∧ binding "constructor" = some 4 ∧
    outside "assert" = true ∧ outside "Promise" = true ∧
    Target.thenMethod.reference = some 3 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem with_ok (f : Form) (ok : f.correct = true) : f.tests = some f.expected := by
  cases f with
  | withRequest method ctor =>
    cases method <;> cases ctor <;> first | rfl | cases ok
  | _ => rfl

theorem with_pass (f : Form) (ok : f.correct = true) :
    ∀ c ∈ f.expected, c.actual = c.expected := by
  cases f with
  | withRequest method ctor =>
    intro c seen
    cases seen with
    | head => rfl
    | tail _ h =>
      cases h with
      | head => rfl
      | tail _ e => cases e
  | _ => intro c seen; cases seen

theorem with_failed (method ctor : Target)
    (bad : (Form.withRequest method ctor).correct = false) :
    ∃ xs, withBindings method ctor = some xs ∧ ∃ c ∈ xs, c.actual ≠ c.expected := by
  cases method with
  | promise =>
    cases ctor <;>
      exact ⟨[⟨3,4⟩],rfl,_,.head _,by decide⟩
  | thenMethod =>
    cases ctor with
    | promise => cases bad
    | thenMethod =>
      exact ⟨[⟨3,3⟩,⟨4,3⟩],rfl,_,.tail _ (.head _),by decide⟩

end JsProof.Test262.DynamicActive
