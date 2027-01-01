import FlowTemporalCalendarISO

/-!
Decide the existing host-parameterized calendar relation. Distinguish
the ISO annotation/default route from a bare calendar field and query
the actual host in each applicable route. No premise fixes a particular
list of additional calendars.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarComposition
open Objects Objects.Temporal TemporalCalendar
open TemporalInvalid (Site Fixture Attempt Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V num key)
open Values (Text Datum)
variable {S : Type} {w t u z : World S} {r : TemporalInvalid.Realm} {strict field : Bool}
  {i j a : ObjectId} {p : TemporalCalendar.Program} {e : TypeErrorInfo} {env : CalendarId.Host}
  {x v : V} {f : Fault} {c : Cell} {cells : List Cell} {step : Attempt}

open CalendarId (Host Accepts Prefix plausible)
open ISO (isoId valueOK lowerASCII)
variable {src : Text}

def inspectable (src : Text) : Bool := plausible src && !ISO.rejected src

theorem inspectable_iff : inspectable src = true ↔ Prefix src := by
  rw [inspectable,Bool.and_eq_true,Bool.not_eq_true',Prefix]
  refine and_congr_right fun _ => ?_
  constructor
  · intro ok
    rw [ISO.rejected] at ok
    cases h : ISO.inspect src with
    | error => rw [h] at ok; cases ok
    | ok u =>
      obtain ⟨ns,possible⟩ := inspect_iff.mp h
      exact ⟨ns,u,possible⟩
  · rintro ⟨_,_,possible⟩
    rw [ISO.rejected,ISO.possible possible]

def annotated (env : Host) (src : Text) : Bool :=
  inspectable src &&
    match ISO.tags {} .date src with
    | some a => env.has ((a.calendar.getD isoId).map lowerASCII)
    | none => false

theorem annotated_iff : annotated env src = true ↔
    ∃ a, Prefix src ∧ ISO.tags {} .date src = some a ∧
      env.has ((a.calendar.getD isoId).map lowerASCII) = true := by
  rw [annotated,Bool.and_eq_true,inspectable_iff]
  constructor
  · rintro ⟨ok,hit⟩
    cases got : ISO.tags {} .date src with
    | none => rw [got] at hit; cases hit
    | some a => rw [got] at hit; exact ⟨a,ok,rfl,hit⟩
  · rintro ⟨_,ok,got,hit⟩
    rw [got]
    exact ⟨ok,hit⟩

def bare (env : Host) (field : Bool) (src : Text) : Bool :=
  field && valueOK src && env.has (src.map lowerASCII)

def resolves (env : Host) (field : Bool) (src : Text) : Bool :=
  annotated env src || bare env field src

theorem resolves_iff : resolves env field src = true ↔ Accepts env field src := by
  rw [resolves,Bool.or_eq_true,annotated_iff,bare,Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · rintro (⟨_,ok,got,hit⟩ | ⟨⟨yes,grammar⟩,hit⟩)
    · exact ⟨_,.parsed ok got,hit⟩
    · exact ⟨_,.bare yes grammar,hit⟩
  · rintro ⟨_,input,hit⟩
    cases input with
    | parsed ok got => exact .inl ⟨_,ok,got,hit⟩
    | bare yes grammar => exact .inr ⟨⟨yes,grammar⟩,hit⟩

theorem universal (no : CalendarId.mayResolve field src = false) (env : Host) :
    resolves env field src = false :=
  Bool.eq_false_iff.mpr (fun h => CalendarId.denied no env (resolves_iff.mp h))

end JsProof.Test262.TemporalCalendarComposition
