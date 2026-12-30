import Test262TemporalFutureSyntax

/-!
A constructor stores a calendar identifier as well as a numeric
coordinate. Support is an explicit parameter. No date fields need
to be projected through an implementation's calendar database.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarMismatch
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live Ready Enters MemberLookup)
open TemporalBuiltin (Bound bound)
open TemporalFuture (calendarIndex)
open CalendarId (Host)
open TemporalLex (Reader take word string)
open Assign (bind_some_iff)
open GeneratorMeta (guarded)

/-- Canonical spellings for the calendar-slot fragment. Aliases and
embedded annotations use different recognition rules. -/
def identifiers : List String :=
  ["buddhist","chinese","coptic","dangi","ethioaa","ethiopic","gregory",
   "hebrew","indian","islamic-civil","islamic-tbla","islamic-umalqura",
   "iso8601","japanese","persian","roc"]

def canonical (id : Text) := CalendarId.known id && (identifiers.map ascii).contains id

theorem known {id} (ok : canonical id = true) : CalendarId.known id = true :=
  (Bool.and_eq_true_iff.mp ok).1

structure Entry where
  payload : Payload
  calendar : Text
  deriving Repr, Lean.ToExpr

def Entry.family (x : Entry) := x.payload.family

/-- Evaluate exactly the original coordinates, keeping the reference
day after the calendar in PlainYearMonth. The ISO argument sequence
selects the same numerical slots. -/
def isoArgs (a : Input) (k : Nat) : Input :=
  ⟨a.family,a.args.take k ++ [.missing] ++ a.args.drop (k+1)⟩

def readCalendar (a : Input) : Option Entry := do
  let k ← calendarIndex a.family
  let .text id ← TemporalConstruct.atIndex a.args k | none
  guard (canonical id)
  let v ← (isoArgs a k).evaluate
  return ⟨v,id⟩

structure Loaded (a : Input) (x : Entry) : Prop where
  canonical : canonical x.calendar = true
  position : ∃ k, calendarIndex a.family = some k ∧
    TemporalConstruct.atIndex a.args k = some (.text x.calendar) ∧
    (isoArgs a k).Valid x.payload
  family : x.family = a.family
  valid : x.payload.valid = true

theorem loaded {a x} (ok : readCalendar a = some x) : Loaded a x := by
  obtain ⟨k,idx,rest⟩ := bind_some_iff.mp ok
  obtain ⟨value,hit,rest⟩ := bind_some_iff.mp rest
  cases value <;> try cases rest
  next id =>
    obtain ⟨_,yes,rest⟩ := bind_some_iff.mp rest
    obtain ⟨v,read,last⟩ := bind_some_iff.mp rest
    cases last
    have valid := TemporalConstruct.valid read
    exact ⟨guarded yes,⟨_,idx,hit,valid⟩,valid.2.2.1,valid.2.2.2⟩

def Available (h : Host) (x : Entry) := h.has x.calendar = true

theorem represented {a x} (h : Loaded a x) : Available CalendarId.all x :=
  known h.canonical

end JsProof.Test262.TemporalCalendarMismatch
