import ObjectTemporalStringPrecisionRender
import Test262TemporalPrecisionBag

/-!
Use each family's display read order. Numeric fractional digits
select a supported precision, then an explicit smallestUnit takes
priority. Looking up an omitted option follows its prototype chain.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringPrecision
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Options (Field Step)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.StringPrecision (Setting annotation printValue Printed)
open TemporalInvalid (Realm Site Ready Live)
open TemporalPrecision (Entries Bag Pristine Seen)
open TemporalLex (Reader take word string endTest)

def digits : V → Option Render.Precision
  | .primitive .undef => some .auto
  | .primitive (.text s) => if s = ascii "auto" then some .auto else none
  | .primitive (.number n) =>
    if n = Number.ofNat 0 then some .second
    else if n = Number.ofNat 3 then some .milli
    else if n = Number.ofNat 6 then some .micro
    else if n = Number.ofNat 9 then some .nano
    else none
  | _ => none

def read (b : Bag) (order : List Step) (k : Field) : V :=
  if order.any (fun step => decide (step = .get k)) then b.lookup k else .undef

def text (v : V) : Option Text :=
  match v with
  | .primitive (.text s) => some s
  | _ => none

def permitted (b : Bag) : Step → Bool
  | .get .fractionalSecondDigits => (digits (b.lookup .fractionalSecondDigits)).isSome
  | step =>
    match b.lookup step.field with
    | .primitive .undef => true
    | .primitive (.text _) => decide (step.check .display (fun k => text (b.lookup k)) = .next)
    | _ => false

def format (b : Bag) (order : List Step) : Option Setting := do
  let get := read b order
  let d ← digits (get .fractionalSecondDigits)
  let p ← match text (get .smallestUnit) with
    | none => some d
    | some unit => (Options.unitName unit).bind Render.precision
  let m ← match text (get .roundingMode) with
    | none => some Mode.trunc
    | some x => Rounding.readMode x
  let tag ← annotation (text (get .calendarName))
  guard (get .timeZone = .undef ∧ get .offset = .undef ∧ get .timeZoneName = .undef)
  return ⟨p,m,tag⟩

def settings (f : Family) (b : Bag) : Option Setting :=
  match Options.readOrder .display f with
  | none => none
  | some order => if order.all (permitted b) then format b order else none

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {b : Bag}
  {i j fn : ObjectId} {cfg : Setting} {v : Payload}

def inspected (w : World S) (i : ObjectId) (b : Bag) : Step → Prop
  | .get k => Seen w i b k
  | .validate .. => True

inductive Trace (w : World S) (i : ObjectId) (b : Bag) : List Step → Prop where
  | done : Trace w i b []
  | more {s ss} : inspected w i b s → permitted b s = true → Trace w i b ss → Trace w i b (s::ss)

theorem trace {plan} (seen : ∀ k, Seen w i b k)
    (ok : List.all plan (permitted b) = true) : Trace w i b plan := by
  induction plan with
  | nil => exact .done
  | cons s ss ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    refine .more ?_ one (ih rest)
    cases s with
    | get k => exact seen k
    | validate _ _ => exact True.intro

def Resolved (w : World S) (i : ObjectId) (f : Family) (b : Bag) (cfg : Setting) :=
  ∃ order, Options.readOrder .display f = some order ∧ Trace w i b order ∧ format b order = some cfg

theorem resolved (seen : ∀ k, Seen w i b k) (ok : settings f b = some cfg) :
    Resolved w i f b cfg := by
  unfold settings at ok
  split at ok
  · cases ok
  rename_i order gate
  split at ok
  · rename_i valid
    exact ⟨order,gate,trace seen valid,ok⟩
  · cases ok

end JsProof.Test262.TemporalStringPrecision
