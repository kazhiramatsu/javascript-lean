import Test262IntlDateFractionRead
import Test262IntlDateFractionTenth
import Test262IntlDateEdgeRun
import ObjectIntlDateFractionObserve
import Test262NumberSurfaceRealm

/-!
A valid number literal, sign or minimum subnormal produces the same window as positive zero. Use the selected window for the baseline and every actual result. The catalog is quantified once per formatter rather than chosen separately at each call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateFraction
open Values Objects


set_option exponentiation.threshold 4096
open Intl.DateFraction (Catalog Same Tiny)
open Intl.DateClip (inputs Window Returned)
open Intl.DateConflict (Field)
open IntlDateEdge (Clock)
open NumberSurface (Constant)

def right (range : Bool) (now : Clock) :=
  if range then some (Number.ofInt now.milliseconds) else none

def window (range : Bool) (now : Clock) : Window :=
  (0,if range then some now.milliseconds else none)

theorem base (range : Bool) (now : Clock) : inputs .posZero (right range now) =
    some (window range now) := by
  cases range with
  | false => rfl
  | true =>
    change Intl.DateClip.clipped _ (some (Dates.TimeClip.run (Number.ofInt now.milliseconds))) = _
    rw [Dates.TimeClip.exact now.valid]
    rfl

def Origin : Term → Prop
  | .zero neg => (Term.zero neg).value = if neg then .negZero else .posZero
  | .minimum neg =>
    IntrinsicOwn.Reads NumberSurface.world NumberSurface.number (Intl.Options.field "MIN_VALUE")
      (.primitive (.number Constant.minimum.value)) ∧
    (Term.minimum neg).value.finiteUnits = some (neg,1)
  | .tenth neg d => Decimal.Rounded neg d 10 (Term.tenth neg d).value

theorem origin (x : Term) : Origin x := by
  cases x with
  | zero sign => cases sign <;> rfl
  | minimum sign => exact ⟨NumberSurface.readable .minimum,by cases sign <;> rfl⟩
  | tenth neg d => exact decimal neg d

structure Observation (p : Program) (x : Term) (now : Clock) : Prop where
  expression : Origin x
  small : Tiny x.value
  common : ∃ w z, inputs x.value (right p.range now) = some w ∧
    inputs .posZero (right p.range now) = some z ∧ w = z ∧
    Returned p.parts x.value (right p.range now) w ∧
    Returned p.parts .posZero (right p.range now) z ∧
    ∀ c : Catalog,
      Intl.DateClip.format c.pattern p.parts w = Intl.DateClip.format c.pattern p.parts z ∧
      Same p.range p.parts (c.rows w) (c.rows z)

theorem observation {x : Term} (valid : x.valid = true) (p : Program) (now : Clock) :
    Observation p x now := by
  have actual := (Intl.DateFraction.same (tiny valid) _).trans (base p.range now)
  exact ⟨origin x,tiny valid,_,_,actual,base p.range now,rfl,
    Intl.DateClip.returned actual _,Intl.DateClip.returned (base p.range now) _,
    fun c => Intl.DateFraction.stable c _ _ rfl⟩

def hours : Intl.DatePlain.Request := ⟨[.hour,.minute,.second],none⟩

structure Passed (p : Program) : Prop where
  options : Intl.DatePlain.get .dateTime true hours = some hours ∧
    hours.fields.all (fun f => !f.rule.reject (Intl.Options.ascii "numeric")) = true
  created : ∀ h proto, IntlDateZoned.Dispatched h proto
  clock : p.range = true → DateStatics.Loads 5 "now" (.object 7)
  inhabited : p.terms.isEmpty = false
  all : ∀ now x, x ∈ p.terms → Observation p x now

theorem verified {p} (ok : verify p = true) : Passed p := by
  obtain ⟨pos,terms⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨⟨rfl,rfl⟩,IntlDateZoned.dispatched,fun _ => IntlDateEdge.now_method,
    (Bool.not_eq_true' _).mp pos,fun now x member =>
      observation ((Values.checked_all ..).mp terms x member) p now⟩

end JsProof.Test262.IntlDateFraction
