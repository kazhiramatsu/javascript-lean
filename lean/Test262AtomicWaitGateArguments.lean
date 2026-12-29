import Test262AtomicAccess
import Test262Decimal

/-!
DoWait and Atomics.notify use different shared-storage checks. These fixed views and callback arguments cover operations that end before queue lookup. Timeouts and agent behavior beyond that boundary remain external.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWaitGate
open Objects.TypedArrays (Element Fixed Witness)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Target Request Location Fault Read)

structure Layout where
  big : Bool
  shared : Bool
  count : Nat
  deriving Lean.ToExpr, Repr

def Layout.fixed (l : Layout) : Fixed :=
  ⟨1,0,if l.big then .bigInt64 else .int32,l.count⟩

def Layout.target (l : Layout) : Target := ⟨some l.fixed.record,l.shared⟩

theorem layout (l : Layout) :
    l.fixed.record.length = some l.count ∧ l.fixed.view.Fits l.fixed.size ∧
    l.fixed.size = l.count * (if l.big then 8 else 4) := by
  refine ⟨l.fixed.length,l.fixed.fits,?_⟩
  cases l with | mk big shared n => cases big <;> rfl

inductive Poison where
  | simple | valueOf | primitive
  deriving Lean.ToExpr, DecidableEq, Repr

inductive Declarations where
  | none | single (message : Bool) | both | sameMessage
  deriving Lean.ToExpr, DecidableEq, Repr

def Declarations.bound : Declarations → Poison → Bool
  | .single _, .simple | .both, .valueOf | .both, .primitive
  | .sameMessage, .valueOf | .sameMessage, .primitive => true
  | _, _ => false

def Poison.name : Poison → String
  | .simple => "poisoned"
  | .valueOf => "poisonedValueOf"
  | .primitive => "poisonedToPrimitive"

/-- The number hint is an explicit argument to @@toPrimitive. Ordinary
valueOf takes no arguments. Both callback shapes throw before returning. -/
def Poison.args : Poison → List Text
  | .primitive => [ascii "number"]
  | _ => []

def Poison.reason (defs : Declarations) (x : Poison) : Option Text :=
  match x,defs with
  | .simple,.single false => none
  | .primitive,.both => some (ascii "passing a poisoned object using @@ToPrimitive")
  | _,_ => some (ascii "should not evaluate this code")

inductive Arg where
  | natural (n : Nat)
  | negative (magnitude : Nat)
  | fraction
  | infinity (neg : Bool)
  | bigZero
  | symbol (desc : Option Text)
  | trap (binding : Poison)
  deriving Lean.ToExpr, Repr

def Arg.bound (defs : Declarations) : Arg → Bool
  | .trap hook => defs.bound hook
  | _ => true

inductive Slot where
  | index | count | int32 | int64 | timeout
  deriving Lean.ToExpr, DecidableEq, Repr

/-- Natural sizes admitted by this fragment are exact binary64 integers.
Negative integers are used solely as indices. The fractional token is
the magnitude 7.999, with the sign supplied by unary negation. -/
def Arg.fits (defs : Declarations) (slot : Slot) (x : Arg) : Bool :=
  x.bound defs && match x with
  | .trap _ | .symbol _ => true
  | .bigZero => slot == .int64
  | .natural n => match slot with
    | .index | .count => decide (n ≤ 9007199254740991)
    | .int32 | .timeout => n == 0
    | .int64 => false
  | .negative n => slot == .index && decide (n ≤ 9007199254740991)
  | .fraction | .infinity _ => slot == .index

def fraction : Number := (Decimal.ofRatio true 7999 1000).getD .nan

theorem rounded : Decimal.Rounded true 7999 1000 fraction ∧
    Objects.ArraySearch.truncate fraction = .negative 6 ∧
    AtomicAccess.numberIndex fraction = .error .rangeError := by
  obtain ⟨n,dec⟩ := Decimal.ofRatio_total true 7999 (show 0 < 1000 by decide)
  refine ⟨(Decimal.ofRatio_iff _ _ _ _).mp ?_,rfl,rfl⟩
  rw [fraction,dec]
  rfl

inductive Event where
  | convert (slot : Slot)
  | call (slot : Slot) (receiver : Poison) (args : List Text) (thrown : Option Text)
  deriving Lean.ToExpr, Repr

def Arg.events (defs : Declarations) (slot : Slot) : Arg → List Event
  | .trap hook => [.convert slot,.call slot hook hook.args (hook.reason defs)]
  | _ => [.convert slot]

/-- A valid count is a non-negative integer in this fragment. A valid
value or timeout is zero in its corresponding domain. Other admitted
arguments end in an abrupt completion. -/
def Arg.coerce (slot : Slot) : Arg → Except Fault Nat
  | .trap _ => .error .test262Error
  | .symbol _ => .error .typeError
  | .natural n => if slot == .index then AtomicAccess.numberIndex (.ofNat n) else .ok n
  | .negative n => AtomicAccess.numberIndex (.ofInt (-(n : Int)))
  | .fraction => AtomicAccess.numberIndex AtomicWaitGate.fraction
  | .infinity b => AtomicAccess.numberIndex (if b then .negInfinity else .posInfinity)
  | .bigZero => .ok 0

theorem throws_iff : Arg.coerce slot x = .error .test262Error ↔ ∃ hook, x = .trap hook := by
  have numeric (n : Number) : AtomicAccess.numberIndex n ≠ .error .test262Error := by
    unfold AtomicAccess.numberIndex
    cases Objects.DataViews.toIndex n <;> intro h <;> cases h
  constructor
  · intro h
    cases x with
    | trap p => exact ⟨p,rfl⟩
    | symbol | bigZero => cases h
    | natural n =>
      rw [Arg.coerce] at h
      split at h
      · exact False.elim (numeric _ h)
      · cases h
    | negative n => exact False.elim (numeric (.ofInt (-(n : Int))) h)
    | fraction => exact False.elim (numeric fraction h)
    | infinity b => exact False.elim (numeric (if b then .negInfinity else .posInfinity) h)
  · rintro ⟨_,rfl⟩; rfl

end JsProof.Test262.AtomicWaitGate
