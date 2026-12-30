import Test262TemporalLocaleFormat
import Test262TemporalIntlCalendarBrand
import Test262TemporalDurationLimitRead

/-!
CreateDateTimeFormat checks explicit components before checking date-only and time-only conflicts. A present undefined style still has an own data descriptor. It does not select any style.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStyleCheck
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm text)
open TemporalTypes (Available TypeErrorInfo)
open TemporalIntlCalendar (ErrorReady)
open TemporalLocaleFormat (Bag KeyPart LocaleArg Call Live Prepare componentValue)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalStringPrecision (Saved Bound bound)
open TemporalLex (Reader take word string)
open Objects.Temporal.LocaleFormat (Host Language Calendar Request Part Style)

inductive Choice where
  | date | time
  deriving DecidableEq, Lean.ToExpr

def Choice.name : Choice → String
  | .date => "dateStyle"
  | .time => "timeStyle"

def Choice.simple : Choice → Bag
  | .date => .date (some .short)
  | .time => .time (some .short)

def Choice.pick (p : Part) (s : Option Style) : Choice → Bag
  | .date => .onDate p s
  | .time => .onTime p s

structure Probe where
  call : Call
  throws : Bool
  deriving Lean.ToExpr

def one (style : Choice) (raises : Bool) : Probe :=
  ⟨⟨.en,style.simple,""⟩,raises⟩

def both (loc : LocaleArg) : Probe := ⟨⟨loc,.both,""⟩,true⟩

def picked (p : Part) (raises : Bool) (style : Choice) : Probe :=
  ⟨⟨.en,style.pick p (if raises then some .short else none),""⟩,raises⟩

def row (styles : List Choice) (p : Part) :=
  styles.map (picked p true) ++ [picked p false .date,picked p false .time]

inductive Start where
  | single (locale : LocaleArg)
  | loop (pairs : Bool) (parts : List Part) (initial : List Probe) (styles : List Choice)
  deriving Lean.ToExpr

structure Program where
  id : String
  input : Input
  calendar : Calendar
  start : Start
  deriving Lean.ToExpr

def Start.initial : Start → List Probe
  | .single l => [both l]
  | .loop _ _ xs _ => xs

def Probe.ok (v : Payload) (c : Calendar) (p : Probe) :=
  if p.throws then (p.call.request v.family).isNone
  else p.call.ok v c .typed

def Start.ok (v : Payload) (c : Calendar) (s : Start) :=
  s.initial.all (Probe.ok v c) &&
  match s with
  | .single _ => true
  | .loop pairs parts _ styles =>
    decide (parts.length ≤ Arrays.maxLength) &&
    parts.all (fun p => (pairs || decide (p = .day ∨ p = .month)) &&
      (row styles p).all (Probe.ok v c))

def check (p : Program) : Bool :=
  p.input.evaluate.any (fun v => p.start.ok v p.calendar)

theorem clashes (p : Part) (k : Choice) (s : Style) (f : Family) (l : Language) :
    LocaleFormat.create f l (k.pick p (some s)).options = none := by
  apply (LocaleFormat.incompatible ..).mpr
  cases k <;> simp [Choice.pick,Bag.options,LocaleFormat.conflict,LocaleFormat.hasStyle]

theorem undefined_style (p : Part) (k : Choice) (f : Family) (l : Language) :
    (LocaleFormat.create f l (k.pick p none).options).isSome = true := by
  cases k <;> simp [Choice.pick,Bag.options,LocaleFormat.create,LocaleFormat.conflict,
    LocaleFormat.hasStyle]

theorem explicit_undefined (p : Part) (k : Choice) :
    TemporalLocaleFormat.prop (k.pick p none)
      (if k = .date then .dateStyle else .timeStyle) = some .undef := by
  cases k <;> rfl

end JsProof.Test262.TemporalStyleCheck
