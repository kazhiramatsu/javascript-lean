import Test262AtomicLockFreeAgent
import Test262TypedArrayObjects

/-!
ToNumber for primitive operands, the recursive hide helper, ordinary object probes, and both BigInt constructor widths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicLockFree
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element)
open Objects.ArraySearch (Offset truncate)

open AtomicNotify (Store Event inspect symbol)
open Compound.ArithmeticNumber (sum)

inductive Numeric where
  | literal (negative : Bool) (coefficient places : Nat)
  | nan
  deriving Lean.ToExpr, Repr

def Numeric.eval : Numeric → Option Number
  | .nan => some .nan
  | .literal neg c 0 => if c ≤ 9007199254740991 then
      some (if neg then (Number.ofNat c).negate else .ofNat c) else none
  | .literal neg c places => Decimal.ofParts neg c (-(places:Int))

/-- The zero test is evaluated inside every invocation. The addition occurs
only after the call in the first argument to plus has returned. -/
def hide (x : Number) : Nat → Number → Option Number
  | 0,_ => none
  | fuel+1,k => do
    if k.truth then
      let next ← sum k (.ofInt (-3))
      let v ← hide x fuel next
      sum v x
    else pure .posZero

inductive Hidden (x : Number) : Nat → Number → Number → Prop where
  | stop : k.truth = false → Hidden x (fuel+1) k .posZero
  | step : k.truth = true → sum k (.ofInt (-3)) = some next →
      Hidden x fuel next v → sum v x = some result → Hidden x (fuel+1) k result

theorem hide_iff : hide x fuel k = some result ↔ Hidden x fuel k result := by
  constructor
  · induction fuel generalizing k result with
    | zero => intro h; cases h
    | succ n ih =>
      intro ok
      rw [hide] at ok
      split at ok
      next yes =>
        obtain ⟨next,sub,more⟩ := unpack ok
        obtain ⟨v,ran,add⟩ := unpack more
        exact .step yes sub (ih ran) add
      next no => cases ok; exact .stop (Bool.eq_false_iff.mpr no)
  · intro ok
    induction ok with
    | stop no => rw [hide,no]; rfl
    | step yes sub _ add ih =>
      rw [hide,yes,ite_eq_left rfl]
      exact repack sub (repack ih add)

theorem hide_three (x : Number) :
    hide x 2 (.ofNat 3) = sum .posZero x := by rfl

inductive Method where
  | valueOf (n : Nat)
  | toString (s : Text)
  deriving Lean.ToExpr, Repr

def Method.raw : Method → Values.Datum
  | .valueOf n => .number (.ofNat n)
  | .toString s => .text s

def Method.key : Method → Objects.Key
  | .valueOf _ => Objects.Conversion.valueOfKey
  | .toString _ => Objects.Conversion.toStringKey

def Method.realm (m : Method) : Store :=
  { extra := []
    nodes := [
      { properties := [(Objects.Conversion.toStringKey,.data (.object 2) true false true),
                       (Objects.Conversion.valueOfKey,.data (.object 3) true false true)] },
      { prototype := some 0, properties := [(m.key,.fresh (.object 4))] },{},{},{} ]}

def Method.ops (m : Method) : Objects.Conversion.Operations (List Event) :=
  { AtomicViews.ops with
    callable := fun _ v => decide (v = .object 2 ∨ v = .object 3 ∨ v = .object 4)
    call := fun h target receiver args => do
      guard (receiver = .object 1 ∧ args = [])
      let k := {h with extra := h.extra ++ [.call receiver args]}
      match target with
      | .object 3 => pure (.normal receiver,k)
      | .object 4 => pure (.normal (.primitive m.raw),k)
      | _ => none }

/-- An expression-bodied arrow ignores the supplied thisArgument. The
ordinary conversion passes the original receiver and no arguments. -/
def Method.asPrimitive (m : Method) : Option (Values.Datum × Store) := do
  let (.normal (.primitive .undef),k) ← inspect m.realm 1 symbol | none
  let (.normal (.primitive v),t) ← Objects.Conversion.ordinary m.ops k 1 .number | none
  pure (v,t)

def Method.events : Method → List Event
  | .valueOf _ => [.exotic,.valueOf,AtomicViews.call]
  | .toString _ => [.exotic,.valueOf,AtomicViews.call,.toString,AtomicViews.call]

theorem Method.called (m : Method) :
    m.asPrimitive = some (m.raw,{m.realm with extra := m.events}) := by
  cases m <;> rfl

def Method.asNumber (m : Method) : Option Number := do
  let (v,_) ← m.asPrimitive
  match v with
  | .number x => some x
  | .text s => NumericText.toNumber s
  | _ => none

theorem Method.first (n : Nat) : (Method.valueOf n).asNumber = some (.ofNat n) := rfl

theorem Method.second (s : Text) :
    (Method.toString s).asNumber = NumericText.toNumber s := rfl

inductive Input where
  | number (n : Numeric)
  | text (s : Text)
  | flag (b : Bool)
  | object (m : Method)
  | hideThree (n : Numeric)
  | width (e : Element)
  deriving Lean.ToExpr, Repr

def Input.value : Input → Option Number
  | .number n => n.eval
  | .text s => NumericText.toNumber s
  | .flag b => some (.ofNat (if b then 1 else 0))
  | .object m => m.asNumber
  | .hideThree n => do hide (← n.eval) 2 (.ofNat 3)
  | .width e => some (.ofNat e.bytes)

theorem Input.width_property (e : Element) :
    TypedArrayFamily.own e .constructor (.named "BYTES_PER_ELEMENT") =
      some (.data (.primitive (.number (.ofNat e.bytes))) false false false) ∧
    (Input.width e).value = some (.ofNat e.bytes) := ⟨rfl,rfl⟩

end JsProof.Test262.AtomicLockFree
