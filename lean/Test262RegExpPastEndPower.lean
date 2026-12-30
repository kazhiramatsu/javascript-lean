import Test262RegExpPastEndTrace
import Test262NumberSurfaceConstants
import Test262CompoundNumbers
import ObjectCompoundPower

/-! Array elements evaluated from parsed literal expressions. Number
addition and subtraction round on the existing binary64 lattice.
For the exponentiation site the only external numeric premise is
the value of 2 ** 32 in this realm. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpPastEnd
open Objects
open Values (Text Number)
open StringScripts (World State getter)
open RegExpExec (execKey lastKey)
open RegExpCore (Code)
open RegExpTemplate (text)
open ArraySearch (toLength truncate)
open Objects.Compound.Power (Engine Inputs ExactAt)
open NumberSurface (Constant)

inductive Term where
  | literal (n : Nat)
  | infinity
  | maximum
  | safe
  | power
  deriving Repr, Lean.ToExpr

def Term.eval (pow : Number) : Term → Option Number
  | .literal n => if n ≤ 2^53 then some (.ofNat n) else none
  | .infinity => some .posInfinity
  | .maximum => some Constant.maximum.value
  | .safe => some Constant.maxSafe.value
  | .power => some pow

structure Index where
  first : Term
  delta : Option (Bool × Nat)
  deriving Repr, Lean.ToExpr

def Index.eval (pow : Number) (e : Index) : Option Number := do
  let n ← e.first.eval pow
  match e.delta with
  | none => return n
  | some (negative,k) =>
    guard (k ≤ 2^53)
    let extra := Number.ofNat k
    Compound.ArithmeticNumber.sum n (if negative then extra.negate else extra)

def power := Number.ofNat (2^32)

theorem operands : Inputs 2 32 :=
  ⟨Number.natural_exact (by decide),Number.natural_exact (by decide),
    Number.natural_exact (by decide)⟩

theorem largest :
    Term.eval power .maximum = some Constant.maximum.value ∧
    Constant.maximum.value.isFinite = true ∧
    (∀ z : Number, z.isFinite = true → z.le Constant.maximum.value = true) :=
  ⟨rfl,rfl,NumberSurface.maximum⟩

def values (pow : Number) : List Index → Option (List Number)
  | [] => some []
  | e :: es => do return (← e.eval pow) :: (← values pow es)

inductive Evaluated (pow : Number) : List Index → List Number → Prop where
  | nil : Evaluated pow [] []
  | cons : e.eval pow = some v → Evaluated pow es vs → Evaluated pow (e::es) (v::vs)

theorem evaluated (ok : values n xs = some vs) : Evaluated n xs vs := by
  induction xs generalizing vs with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    rw [values] at ok
    obtain ⟨a,first,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨rest,seen,endList⟩ := Assign.bind_some_iff.mp more
    cases endList
    exact .cons first (ih seen)

theorem actual {engine : Engine} (ok : values power xs = some vs)
    (hypothesis : ExactAt engine 2 32) :
    Evaluated (engine (.ofNat 2) (.ofNat 32)) xs vs := by
  unfold ExactAt at hypothesis
  rw [hypothesis]
  exact evaluated ok

end JsProof.Test262.RegExpPastEnd
