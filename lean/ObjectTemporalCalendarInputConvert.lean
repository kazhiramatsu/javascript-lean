import ObjectTemporalCalendarExtract
import ObjectTemporalTimeDesignatorClassify

/-!
Constructors call CanonicalizeCalendar on the string itself. The instance
method first runs ParseTemporalCalendarString, including its time-only
grammar and its default when the calendar annotation is absent. Rejection
must hold for every host admitted by CalendarId.Host.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.CalendarInput
open Values (Number Text)
open ISO (isoId lowerASCII)
open CalendarId (Host)

def clock (s : Text) : Bool :=
  match TimeDesignator.classify s, ISO.inspect s, ISO.tags {} .date s with
  | some (.ok _), .ok _, some a =>
    CalendarId.plausible s && a.zone.isNone && decide ((a.calendar.getD isoId).map lowerASCII = isoId)
  | _,_,_ => false

def usesISO (method : Bool) (s : Text) :=
  if method then CalendarId.extracted s || clock s else decide (s.map lowerASCII = isoId)

def rejected (method : Bool) (s : Text) :=
  if method then !CalendarId.mayResolve true s else !CalendarId.known (s.map lowerASCII)

def Available (env : Host) (method : Bool) (s : Text) :=
  if method then CalendarId.Accepts env true s else env.has (s.map lowerASCII) = true

inductive Derivation (env : Host) (s : Text) : Bool → Prop where
  | identifier : s.map lowerASCII = isoId → env.has isoId = true → Derivation env s false
  | extracted : CalendarId.Recognized s → CalendarId.Accepts env true s → Derivation env s true
  | time {t a} : TimeDesignator.Derivation s (.ok t) →
      ISO.tags {} .date s = some a → a.zone = none →
      (a.calendar.getD isoId).map lowerASCII = isoId → CalendarId.Accepts env true s →
      Derivation env s true

variable {m : Bool} {s : Text} {env : Host}

theorem clock_success (h : clock s = true) (env : Host) : Derivation env s true := by
  unfold clock at h
  split at h
  next t st a time ok parsed =>
    rw [Bool.and_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq] at h
    refine .time (TimeDesignator.classified time) parsed h.1.2 h.2 ?_
    obtain ⟨ns,possible⟩ := ISO.inspected ok
    exact ⟨_,.parsed ⟨h.1.1,ns,_,possible⟩ parsed,by rw [h.2]; exact env.mandatory⟩
  next => cases h

theorem iso (ok : usesISO m s = true) (env : Host) : Derivation env s m := by
  cases m with
  | false => exact .identifier (of_decide_eq_true ok) env.mandatory
  | true =>
    change (CalendarId.extracted s || clock s) = true at ok
    rw [Bool.or_eq_true] at ok
    rcases ok with ok | ok
    · have read := CalendarId.recognized ok
      exact .extracted read (read.accepts env)
    · exact clock_success ok env

theorem denied (no : rejected m s = true) (env : Host) : ¬ Available env m s := by
  cases m with
  | true => exact CalendarId.denied (Bool.not_eq_true' _ |>.mp no) env
  | false =>
    intro available
    have known := env.upper (s.map lowerASCII) available
    change (!CalendarId.known (s.map lowerASCII)) = true at no
    rw [known] at no
    cases no

theorem disjoint (ok : usesISO m s = true) (no : rejected m s = true) : False := by
  have fail := denied no CalendarId.minimal
  cases iso ok CalendarId.minimal with
  | identifier eq yes =>
    apply fail
    change CalendarId.minimal.has (s.map lowerASCII) = true
    rw [eq]
    exact yes
  | extracted _ yes | time _ _ _ _ yes => exact fail yes

end JsProof.Objects.Temporal.CalendarInput
