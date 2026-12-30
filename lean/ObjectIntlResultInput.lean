import ObjectIntlResultSlots

/-!
Primitive data options in the order-check fragment. Recognized numeric
literals are integral and below 22. Without accessor effects or callback
invocations these initializations can be checked before the slot projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ResultTable
open Values (Text Number checked_all)
open Options (ascii)
open Options.Record (Bag read)

def permitted (name : String) (s : Service) (value : Literal) : Bool :=
  match s,name,value with
  | .segmenter,"granularity",.str x => ["grapheme","word","sentence"].contains x
  | .plural,"minimumSignificantDigits",.number n
  | .plural,"maximumSignificantDigits",.number n
  | .number,"minimumSignificantDigits",.number n
  | .number,"maximumSignificantDigits",.number n => decide (1 ≤ n ∧ n ≤ 21)
  | .number,"style",.str x => ["decimal","percent","currency","unit"].contains x
  | .number,"currency",.str x =>
    decide ((ascii x).length = 3) && (ascii x).all (fun c => decide (65 ≤ c ∧ c ≤ 90))
  | .number,"currencyDisplay",.str x => ["code","symbol","narrowSymbol","name"].contains x
  | .collator,"numeric",.flag _ => true
  | .collator,"caseFirst",.str x => ["upper","lower","false"].contains x
  | .dateTime,"hourCycle",.str x => ["h11","h12","h23","h24"].contains x
  | .dateTime,"fractionalSecondDigits",.number n => decide (1 ≤ n ∧ n ≤ 3)
  | .dateTime,"weekday",.str x | .dateTime,"era",.str x | .dateTime,"dayPeriod",.str x =>
    ["narrow","short","long"].contains x
  | .dateTime,"timeZoneName",.str x => ["short","long","shortOffset","longOffset",
      "shortGeneric","longGeneric"].contains x
  | .dateTime,k,.str x =>
    ["year","month","day","hour","minute","second"].contains k && ["numeric","2-digit"].contains x
  | _,_,_ => false

def validDigits (b : Bag) : Bool :=
  significant b && decide (read b "minimumSignificantDigits" = num 1) &&
  decide (read b "maximumSignificantDigits" = num 2) &&
  decide (read b "roundingIncrement" = Value.undef) && decide (read b "notation" = Value.undef)

def coupled (f : Form) :=
  match f with
  | .list | .word => Options.Record.accepts f.service f.options
  | .relative => (Options.Record.run .relative f.options ["localeMatcher","style","numeric"]).isSome
  | .collate => decide (read f.options "usage" = Value.undef ∧ read f.options "collation" = Value.undef)
  | .currency =>
    decide (read f.options "style" = text "currency" ∧ read f.options "currency" ≠ Value.undef) &&
      validDigits f.options
  | .significant => validDigits f.options
  | .dayPeriod | .digits | .calendar => decide (read f.options "dateStyle" = Value.undef ∧
      read f.options "timeStyle" = Value.undef ∧ read f.options "formatMatcher" = Value.undef ∧
      read f.options "timeZone" = Value.undef)

def admissible (f : Form) : Bool :=
  (f.fields.all fun (k,v) => permitted k f.service v) && coupled f

structure Admissible (f : Form) : Prop where
  domains : ∀ k v, (k,v) ∈ f.fields → permitted k f.service v = true
  combination : coupled f = true

theorem admittedForm {f} (ok : admissible f = true) : Admissible f := by
  rw [admissible,Bool.and_eq_true,checked_all] at ok
  exact ⟨fun k v hit => ok.1 _ hit,ok.2⟩

theorem digit_bounds {f} (p : Admissible f)
    (uses : f = .currency ∨ f = .significant) :
    read f.options "minimumSignificantDigits" = num 1 ∧
    read f.options "maximumSignificantDigits" = num 2 ∧
    (Number.ofNat 1).lt (.ofNat 2) = true ∧ significant f.options = true := by
  have ok : validDigits f.options = true := by
    have e := p.combination
    rcases uses with h|h
    · subst f; rw [coupled,Bool.and_eq_true] at e; exact e.2
    · subst f; exact e
  rw [validDigits,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨of_decide_eq_true ok.1.1.1.2,of_decide_eq_true ok.1.1.2,?_,ok.1.1.1.1⟩
  rw [Number.natural_lt (by decide) (by decide)]
  rfl

end JsProof.Objects.Intl.ResultTable
