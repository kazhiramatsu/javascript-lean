import Test262BigIntWidth
import Test262BigIntRadix

/-! §§21.2.3.3–4.1. The BigInt prototype is an ordinary object
without [[BigIntData]]. A genuine wrapper works across realms. No
valueOf, toString or @@toPrimitive call can substitute for the slot. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntMethod
open Objects

inductive Method where
  | toString
  | valueOf
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.key : Method → String
  | .toString => "toString"
  | .valueOf => "valueOf"

def Intrinsics :=
  ∀ k : Method, Properties.Method.mk ["BigInt","prototype"] k.key k.key 0 ∈
    Properties.standard "BigInt"

theorem intrinsics : Intrinsics := by
  intro k
  cases k with
  | toString => exact .tail _ (.tail _ (.tail _ (.head _)))
  | valueOf => exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

inductive Origin where
  | current
  | foreign
  deriving Repr, Lean.ToExpr

inductive Receiver where
  | direct (v : Objects.Value)
  | boxed (whereFrom : Origin) (v : Objects.Value)
  | prototype
  | ordinary
  | computed (wrapper : Option Origin) (argument : Objects.Value)
  deriving Repr, Lean.ToExpr

-- The outer option excludes an unsupported or failed receiver
-- expression. The inner option records ThisBigIntValue failure.
def brand : Receiver → Option (Option Int)
  | .direct (.primitive (.big z)) | .boxed _ (.primitive (.big z)) => some (some z)
  | .computed _ argument => do
    let .value z ← BigIntConversion.invoke argument | none
    return some z
  | _ => some none

inductive Branded : Receiver → Int → Prop where
  | direct : Branded (.direct (.primitive (.big z))) z
  | data : Branded (.boxed origin (.primitive (.big z))) z
  | computed : BigIntConversion.Called v (.value z) → Branded (.computed wrapper v) z

theorem brand_iff : brand x = some (some z) ↔ Branded x z := by
  constructor
  · intro ok
    unfold brand at ok
    split at ok
    · cases ok; exact .direct
    · cases ok; exact .data
    · obtain ⟨v,call,rest⟩ := Assign.bind_some_iff.mp ok
      cases v <;> cases rest
      exact .computed (BigIntConversion.called_iff.mp call)
    · cases ok
  · intro valid
    cases valid with
    | computed call => rw [brand,BigIntConversion.called_iff.mpr call];rfl
    | _ => rfl

theorem invalid (bad : brand x = some none) : ∀ z, ¬Branded x z := by
  intro _ yes
  rw [brand_iff.mpr yes] at bad;cases bad

theorem realm_independent (x : Objects.Value) :
    brand (.boxed .foreign x) = brand (.boxed .current x) := by
  cases x with
  | primitive d => cases d <;> rfl
  | _ => rfl

theorem ordinary_never_branded (z : Int) :
    ¬Branded .ordinary z ∧ ¬Branded .prototype z :=
  ⟨invalid rfl _,invalid rfl _⟩

end JsProof.Test262.BigIntMethod
