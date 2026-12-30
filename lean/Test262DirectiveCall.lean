import Test262DirectivePrologue
import ObjectGlobalBinding
import ObjectCallbackFrames
import TestNegativeNames

/-!
The argument of Function.prototype.call is undefined. OrdinaryCallBindThis
either keeps it or selects the callee realm's global receiver. The other
scripts use public and sometimes interface as mutable function-local names.
Reusing declarative cells keeps the global target unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Directive
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take different)

def assigned (strict : Bool) (global : ObjectId) : Objects.Value :=
  if strict then .undef else .object global

theorem binds {S : Type} (box : Assign.Boxing S) (global : ObjectId)
    (h : Heap S) (mode : Bool) :
    ArrayCallback.bindThis box global mode h .undef = some (assigned mode global,h) := by
  cases mode <;> rfl

/-- The comparison holds iff the caller's asserted operator agrees with
the body strictness, independently of global identity and boxing hooks. -/
theorem returns (parent : Bool) (code : Body) (global : ObjectId) :
    assigned (effective parent code) global = .undef ↔ parent = true ∨ Active code := by
  rw [← strict_iff]
  cases effective parent code with
  | false => constructor <;> intro h <;>cases h
  | true => exact ⟨fun _ => rfl,fun _ => rfl⟩

/-- The host's object receiver control preserves the identity in either
mode. Equality with undefined is false on both of these control calls. -/
theorem control {S : Type} (box : Assign.Boxing S) (g : ObjectId)
    (h : Heap S) (mode : Bool) (v : ObjectId) :
    ArrayCallback.bindThis box g mode h (.object v) = some (.object v,h) ∧
    Objects.Value.object v ≠ .undef :=
  ⟨ArrayCallback.object_this,fun eq => by cases eq⟩

def role (x : String) (r : Negative.Names.Role) : Negative.Names.Requirement :=
  ⟨r,⟨x,false⟩⟩

theorem public_name (r : Negative.Names.Role) :
    Negative.Names.Permitted false (role "public" r) ∧
    ¬ Negative.Names.Permitted true (role "public" r) :=
  ⟨⟨rfl,(fun h => nomatch h),fun h => nomatch h⟩,
    fun h => nomatch h.contextual rfl⟩

theorem interface_name (r : Negative.Names.Role) :
    Negative.Names.Permitted false (role "interface" r) ∧
    ¬ Negative.Names.Permitted true (role "interface" r) :=
  ⟨⟨rfl,(fun h => nomatch h),fun h => nomatch h⟩,
    fun h => nomatch h.contextual rfl⟩

def key (x : String) : Key := .string ((bytes x).map Char.toNat)
def number (n : Nat) := Objects.Value.primitive (.number (.ofNat n))

def fresh (o : Object) (other : Bool) : TopLevel.Env :=
  let base : TopLevel.Env := ⟨o,[]⟩
  let e := base.push (key "public") TopLevel.Kind.variable.initial
  if other then e.push (key "interface") TopLevel.Kind.variable.initial else e

def enter (o : Object) (prior : Option Nat) (n : Nat) : Option TopLevel.Env := do
  let initial := fresh o prior.isSome
  let s ← match prior with
    | none => some initial
    | some k => initial.assign (.script false) (key "interface") (number k)
  s.assign (.script false) (key "public") (number n)

theorem slot (o : Object) (prior : Option Nat) (n : Nat) :
    (fresh o prior.isSome).read (.script false) (key "public") = some .undef ∧
    ∃ out, enter o prior n = some out ∧ out.target = o ∧
      out.read (.script false) (key "public") = some (number n) ∧
      ∀ k, prior = some k → out.read (.script false) (key "interface") = some (number k) := by
  cases prior with
  | none => exact ⟨rfl,_,rfl,rfl,rfl,fun _ miss => nomatch miss⟩
  | some k => exact ⟨rfl,_,rfl,rfl,rfl,fun _ eq => by cases eq;rfl⟩

inductive Program where
  | receiver (code : Body) (same : Bool)
  | bindings (code : Body) (prior priorClaim : Option Nat) (n claim : Nat)
  deriving Repr, Lean.ToExpr

def approved : Program → Bool
  | .receiver code same => decide (effective false code = same)
  | .bindings code old oldClaim n want =>
    decide (effective false code = false ∧ old = oldClaim ∧ n = want)

def Observed : Program → Prop
  | .receiver code same =>
    effective false code = same ∧ (same = true ↔ Active code) ∧
      ∀ (S : Type) (box : Assign.Boxing S) (h : Heap S) (global : ObjectId),
        ArrayCallback.BindsThis box global h (effective false code) .undef (assigned same global) h ∧
        (assigned same global = .undef ↔ same = true)
  | .bindings code prior before n want =>
    effective false code = false ∧ prior = before ∧ n = want ∧
      (∀ r, Negative.Names.Permitted false (role "public" r)) ∧
      (∀ r, Negative.Names.Permitted false (role "interface" r)) ∧
      ∀ o, ∃ out, enter o prior n = some out ∧ out.target = o ∧
        out.read (.script false) (key "public") = some (number want) ∧
        ∀ k, before = some k → out.read (.script false) (key "interface") = some (number k)

theorem approved_iff : approved p = true ↔ Observed p := by
  cases p with
  | receiver code same =>
    rw [approved,decide_eq_true_eq]
    constructor
    · intro eq
      cases eq
      refine ⟨rfl,active_iff,?_⟩
      intro S box h g
      refine ⟨ArrayCallback.bindThis_iff.mp (binds box g h _),?_⟩
      rw [returns,strict_iff]
    · exact fun h => h.1
  | bindings code prior before n want =>
    rw [approved,decide_eq_true_eq]
    constructor
    · rintro ⟨ok,rfl,rfl⟩
      exact ⟨ok,rfl,rfl,fun r => (public_name r).1,fun r => (interface_name r).1,
        fun o => (slot o _ _).2⟩
    · rintro ⟨ok,a,b,_⟩;exact ⟨ok,a,b⟩

end JsProof.Test262.Directive
