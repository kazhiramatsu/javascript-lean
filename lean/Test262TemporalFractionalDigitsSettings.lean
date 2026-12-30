import ObjectTemporalFractionalDigitsRender
import Test262TemporalStringPrecision

/-!
GetFractionalSecondDigitsOption is evaluated before the override
by smallestUnit. An out-of-range fractional precision stops the read
plan even if the unit would have selected another width. Unhandled
values give no successful trace or witnessed exception.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFractionalDigits
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Options (Field Step Decision)
open Objects.Temporal.FractionalDigits (Layout Floor numeric Fixed matchesFixed)
open TemporalInvalid (Realm Site Live Caught)
open TemporalPrecision (Entries Bag Pristine Seen)
open TemporalStringPrecision (Saved site)
open TemporalLex (Reader take word string endTest)

def digits : V → Option Layout
  | .primitive .undef => some .auto
  | .primitive (.text s) => if s = ascii "auto" then some .auto else none
  | .primitive (.number n) => numeric n
  | _ => none

def priority (width : Layout) : V → Option Layout
  | .primitive .undef => some width
  | .primitive (.text s) => do
    let p ← (Options.unitName s).bind Render.precision
    return if p = .minute then .minute else .fixed p.width
  | _ => none

def layout (b : Bag) : Option Layout := do
  let w ← digits (b.lookup .fractionalSecondDigits)
  priority w (b.lookup .smallestUnit)

def decision (b : Bag) (step : Step) : Decision :=
  match step with
  | .get .fractionalSecondDigits =>
    match b.lookup .fractionalSecondDigits with
    | .primitive .undef => .next
    | .primitive (.number n) => Options.accept (numeric n).isSome
    | .primitive (.text s) => Options.read true s .fractionalSecondDigits
    | _ => .unknown
  | _ =>
    match b.lookup step.field with
    | .primitive .undef => .next
    | .primitive (.text s) =>
      if step.field = .smallestUnit then step.check .display (fun _ => some s) else .unknown
    | _ => .unknown

def outcome (b : Bag) : List Step → Option (Option Layout)
  | [] => (layout b).map some
  | s::ss =>
    match decision b s with
    | .next => outcome b ss
    | .outOfRange => some none
    | .unknown => none

def eligible (plan : List Step) (b : Bag) :=
  (plan.contains (.get .fractionalSecondDigits) && plan.contains (.get .smallestUnit)) || !b.supplied

def measured (f : Family) (b : Bag) : Option (Option Layout) := do
  let plan ← Options.readOrder .display f
  guard (eligible plan b)
  outcome b plan

theorem floor {x n} : digits (.primitive (.number x)) = some (.fixed n) ↔ Floor x n :=
  FractionalDigits.numeric_iff

theorem invalid {b : Bag} {x} (h : b.lookup .fractionalSecondDigits = .primitive (.number x)) :
    decision b (.get .fractionalSecondDigits) = .outOfRange ↔ ¬ ∃ n, Floor x n := by
  simp only [decision,h,Options.accept]
  cases e : numeric x with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,ite_false,true_iff]
    rintro ⟨n,f⟩
    have v := FractionalDigits.numeric_iff.mpr f
    rw [e] at v
    cases v
  | some u =>
    obtain ⟨n,_,f⟩ := FractionalDigits.fixed e
    constructor
    · intro h; cases h
    · intro no; exact False.elim (no ⟨n,f⟩)

theorem unit_overrides {b : Bag} {w name p}
    (digitsOK : digits (b.lookup .fractionalSecondDigits) = some w)
    (unit : b.lookup .smallestUnit = .primitive (.text name))
    (known : (Options.unitName name).bind Render.precision = some p) :
    layout b = some (if p = .minute then .minute else .fixed p.width) := by
  rw [layout,digitsOK]
  change priority w (b.lookup .smallestUnit) = _
  rw [unit,priority,known]
  rfl

def render (v : Payload) (s : Text) : Layout → Bool
  | .auto => StringPrecision.printValue ⟨.auto,.trunc,.implicitISO⟩ v s
  | .minute => StringPrecision.printValue ⟨.minute,.trunc,.implicitISO⟩ v s
  | .fixed n => decide (n ≤ 9) && matchesFixed n v s

inductive Displayed (v : Payload) (s : Text) : Layout → Prop where
  | auto : StringPrecision.Printed ⟨.auto,.trunc,.implicitISO⟩ v s → Displayed v s .auto
  | minute : StringPrecision.Printed ⟨.minute,.trunc,.implicitISO⟩ v s → Displayed v s .minute
  | fixed {n} : n ≤ 9 → Fixed n v s → Displayed v s (.fixed n)

theorem displayed {v s l} (h : render v s l = true) : Displayed v s l := by
  cases l with
  | auto => exact .auto (StringPrecision.printed h)
  | minute => exact .minute (StringPrecision.printed h)
  | fixed n =>
    obtain ⟨bound,pass⟩ := Bool.and_eq_true_iff.mp h
    exact .fixed (of_decide_eq_true bound) (FractionalDigits.fixed_width pass)

end JsProof.Test262.TemporalFractionalDigits
