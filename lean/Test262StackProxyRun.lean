import Test262StackProxyTrace
import Test262StackAccessObserve

/-!
Validate both traces and all assertion operands. Each minimum is checked against the proven exact two-event history. A false trap result causes TypeError, while a thrown Sentinel is checked by its constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackProxy
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open StackAccess (V key home start)
open JsProof.Objects.Proxies (Method Link)
open JsProof.Objects.Properties (Fields Field)

open JsProof.Objects.Proxies.Forward (ordinaryLookup)
open JsProof.Objects.Proxies.Forward.Mutations (API)

structure InitialCheck where
  minimum : Nat
  tag : Text
  key : Text
  deriving Repr, Lean.ToExpr, DecidableEq

def InitialCheck.ok (a : InitialCheck) :=
  a.minimum ≤ 2 ∧ a.tag = ascii "gOPD" ∧ a.key = ascii "stack"

def InitialCheck.accept (a : InitialCheck) :=
  decide (a.minimum ≤ 2 ∧ a.tag = ascii "gOPD" ∧ a.key = ascii "stack")

structure SetterCheck where
  key : Text
  value : Text
  visited : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

def expectedSet (v : Text) : SetterCheck := ⟨ascii "stack",v,true⟩

structure Definition where
  key : Text
  value : Text
  writable : Bool
  enumerable : Bool
  configurable : Bool
  hasGet : Bool
  hasSet : Bool
  target : Text
  deriving Repr, Lean.ToExpr, DecidableEq

def expectedDefinition (v : Text) : Definition :=
  ⟨ascii "stack",v,true,true,true,false,false,v⟩

inductive Mode where
  | errors | around | pair
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Program where
  | reject (v s w : Text)
  | throws (a v s w : Text)
  | wrap (v : Text) (peek : InitialCheck) (set : SetterCheck)
  | pair (v : Text) (peek : InitialCheck) (defined : Definition)
      (s w : Text) (set : SetterCheck) (target : Text)
  deriving Repr, Lean.ToExpr

def Run : Program → Prop
  | .reject v s w => Refused v s w
  | .throws a v s w => Abrupt a v s w
  | .wrap v .. => Wrapped v ∧ SetterLog (done v) outer.owner v
  | .pair v _ _ s w .. => Logs v s w

theorem executed (p : Program) : Run p := by
  cases p with
  | reject => exact refused _ _ _
  | throws => exact abrupt _ _ _ _
  | wrap => exact around _
  | pair => exact logs _ _ _

def Tests (m : Mode) : Program → Prop
  | .reject .. | .throws .. => m = .errors
  | .wrap v peek verdict => peek.ok ∧ m = .around ∧ verdict = expectedSet v
  | .pair v peek d _ w verdict target => peek.ok ∧ m = .pair ∧ d = expectedDefinition v ∧
      verdict = expectedSet w ∧ target = w

def approved (m : Mode) : Program → Bool
  | .reject .. | .throws .. => decide (m = .errors)
  | .wrap v peek verdict => peek.accept && decide (m = .around ∧ verdict = expectedSet v)
  | .pair v peek d _ w verdict target => peek.accept && decide (m = .pair ∧ d = expectedDefinition v ∧
      verdict = expectedSet w ∧ target = w)

def Observed (m : Mode) (p : Program) := StackAccess.Visible .set ∧ Run p ∧ Tests m p

theorem accepts (a : InitialCheck) : a.accept = true ↔ a.ok := decide_eq_true_iff

theorem approved_iff : approved m p = true ↔ Observed m p := by
  have proof : approved m p = true ↔ Tests m p := by
    cases p with
    | reject | throws => exact decide_eq_true_iff
    | wrap | pair => rw [approved,Tests,Bool.and_eq_true,accepts,decide_eq_true_eq]
  exact ⟨fun ok => ⟨StackAccess.visible _,executed p,proof.mp ok⟩,fun ok => proof.mpr ok.2.2⟩

end JsProof.Test262.StackProxy
