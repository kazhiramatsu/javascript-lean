import Test262IntlIntrinsicDate
import ObjectIntlIntrinsicDecimal
import Test262BigIntMethodValue
import Test262BoxedBrand
import Test262IntlMathRangeCheck

/-!
The numeric and String paths perform the brand check or both ToString operations before using the intrinsic. No user conversion occurs for these primitive receivers. A separate normal-completion projection admits arbitrary successful default data for scripts with no result assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIntrinsic
open Values Objects


open Intl.Intrinsic
open Intl.Options (ascii)
open IntlConstruction (ctor proto)
open IntlRangeErrors (Setup)
open Objects.Intl
open Intl.MathRange (Amount)
abbrev Clock := Dates.CallNow.Reading

def big (p : Bool) : Int := if p then 12345 else 0
def numeric (p : Bool) : Number := if p then hundredths else Number.ofNat 0

structure Big (p : Bool) : Prop where
  brand : BigIntMethod.Branded (.direct (.primitive (.big (big p)))) (big p)
  prepared : Entered .big p (frame .big p)
  magnitude : big p = Int.ofNat (if p then large.coefficient else 0)
  scale : large.places = 0

theorem bigReady (p : Bool) : Big p :=
  ⟨.direct,entered (live _ _),by cases p <;> rfl,rfl⟩

structure Numeric (p : Bool) : Prop where
  brand : BoxedBrand.ThisValue .number [] (.primitive (.number (numeric p))) (.number (numeric p))
  prepared : Entered .number p (frame .number p)
  primitive : if p then
    Decimal.ofRatio false 123 100 = some (numeric p) ∧
    NumberText.render (numeric p) = some (ascii "1.23") ∧ Intl.Round.Exact (ascii "1.23") small
    else IntlMathRange.amount IntlLocaleRange.codec (.number (numeric p)) = some (.integer 0)

theorem numberReady (p : Bool) : Numeric p := by
  refine ⟨.direct rfl,entered (live _ _),?_⟩
  cases p
  · change IntlMathRange.amount IntlLocaleRange.codec (.number (Number.ofNat 0)) = some (.integer 0)
    kernel_rfl
  · exact decimalLiteral

def that (p : Bool) := if p then "A" else "b"

structure Compared (p : Bool) : Prop where
  present : Strings.nullish (string "a") = false
  left : ∀ h, Strings.toText Intl.Options.Range.ops h (string "a") = some (.normal (ascii "a"),h)
  right : ∀ h, Strings.toText Intl.Options.Range.ops h (string (that p)) =
    some (.normal (ascii (that p)),h)
  prepared : Entered .text p (frame .text p)
  omitted : Route.text.request p = []

theorem compared (p : Bool) : Compared p :=
  ⟨rfl,fun _ => rfl,fun _ => by cases p <;> rfl,entered (live _ _),by cases p <;> rfl⟩

def enGuard (k : Route) := let h := before k
  let t := ((made h).allocate (ArrayCallback.Dense.buffer (some 0) [string "en"])).2
  ∀ A (next : Resolve.Continue Unit A), Resolve.construct k.service (IntlConstruction.ops h)
    (fun _ => proto) ctor Setup.indexOps (string "en") .undef h next =
    next h.nodes.length [ascii "en"] .undef t

theorem guardReady (k : Route) : enGuard k := by
  have got := (selected k).prototype
  have ok : instanceAt (IntlConstruction.ops (before k)) (fun _ => proto) ctor (before k) =
      some (.normal (before k).nodes.length,made (before k)) := by
    have hit : Get (IntlConstruction.ops (before k)).calls (before k) ctor
        ConstructorRealm.protoKey (.object ctor) (IntlConstruction.ops (before k)).fuel
        (.normal (.object proto),before k) := got
    rw [instanceAt,ConstructorRealm.own_object hit];rfl
  have tag : Canonical.collect [] [ascii "en"] = some [ascii "en"] := by kernel_rfl
  have list : Canonical.collectInput Setup.indexOps (made (before k)) (string "en") =
      some (.normal [ascii "en"],
        ((made (before k)).allocate (ArrayCallback.Dense.buffer (some 0) [string "en"])).2) :=
    Canonical.one IntlConstruction.calls Intl.Options.Range.ops tag
  intro A next
  rw [Resolve.allocated ok,Resolve.start,list]
  cases k <;> rfl

def Installed : Route → Prop
  | .big => Big false
  | .number => Numeric false
  | .date => ThreeDates
  | .text => Compared false

theorem installed (k : Route) : Installed k := by
  cases k with
  | big => exact bigReady false
  | number => exact numberReady false
  | date => exact threeDates
  | text => exact compared false

structure Weights where
  key : Text → Nat
  negative : Number
  positive : Number

def Weights.compare (w : Weights) (a b : Text) : Number :=
  if w.key a < w.key b then w.negative
  else if w.key b < w.key a then w.positive else .posZero

def Weights.defaultCase (w : Weights) : Prop :=
  w.key (ascii "a") < w.key (ascii "A") ∧ w.negative = Number.ofInt (-1)

def UnitMatch := ∀ w : Weights, w.defaultCase →
  w.compare (ascii "a") (ascii (that true)) = Number.ofInt (-1)

theorem unitMatch : UnitMatch := by
  intro w en
  change w.compare (ascii "a") (ascii "A") = _
  rw [Weights.compare,ite_eq_left en.1,en.2]

def Completed (k : Route) : Prop :=
  match k with
  | .big => Big true ∧ Formatted large (ascii "12,345")
  | .number => Numeric true ∧ Formatted small (ascii "1.23")
  | .date => (∀ t, Dated true (frame .date true) t .all) ∧ Wide
  | .text => Compared true ∧ UnitMatch

theorem completed (k : Route) : Completed k := by
  cases k with
  | big => exact ⟨bigReady _,grouped⟩
  | number => exact ⟨numberReady _,fraction⟩
  | date => exact ⟨fun t => dated (live _ _) t _,wide⟩
  | text => exact ⟨compared _,unitMatch⟩

end JsProof.Test262.IntlIntrinsic
