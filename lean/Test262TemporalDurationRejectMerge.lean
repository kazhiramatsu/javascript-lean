import Test262TemporalDurationRejectAccess

/-!
Apply partial fields to their actual defaults. Duration.prototype.with
takes missing fields from the receiver. The duration conversion used by
add and subtract fills them with zero. Both branches check for a missing
duration before enforcing signs and representable bounds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalDurationReject
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)

def component (xs : Fields) (k : Part) (fallback : Int) :=
  match get k xs with
  | some (.integer n) => n
  | _ => fallback

def merge (d : Duration) (xs : Fields) : Duration where
  years := component xs .years d.years
  months := component xs .months d.months
  weeks := component xs .weeks d.weeks
  days := component xs .days d.days
  hours := component xs .hours d.hours
  minutes := component xs .minutes d.minutes
  seconds := component xs .seconds d.seconds
  milliseconds := component xs .milliseconds d.milliseconds
  microseconds := component xs .microseconds d.microseconds
  nanoseconds := component xs .nanoseconds d.nanoseconds

def outcome (d : Duration) (xs : Fields) : Option Fault :=
  if !scan xs durationKeys then none
  else if present xs durationKeys then
    if (merge d xs).valid then none else some .range
  else some .type

inductive Invalid (d : Duration) (xs : Fields) : Fault → Prop where
  | missing : (¬ AnyField xs durationKeys) → Invalid d xs .type
  | range : AnyField xs durationKeys → (merge d xs).valid = false → Invalid d xs .range

def Rejected (w : World S) (j : ObjectId) (d : Duration) (xs : Fields) (f : Fault) :=
  w.internal j = none ∧ Access w j xs durationKeys ∧ Invalid d xs f

variable {S : Type} {r : Realm} {w t : World S} {s : Site} {e : TypeErrorInfo} {fn i j : ObjectId} {a : Shape} {ks : List Part} {xs : Fields} {d : Duration} {f : Fault}

theorem rejected (h : Stored r fn w a j) (clean : Pristine r fn w)
    (ok : outcome d a.fields = some f) : Rejected w j d a.fields f := by
  rw [outcome] at ok
  cases done : scan a.fields durationKeys with
  | false => rw [done] at ok; cases ok
  | true =>
    refine ⟨h.2,access h clean done,?_⟩
    rw [done] at ok
    cases fields : present a.fields durationKeys with
    | false =>
      rw [fields] at ok
      cases ok
      exact .missing fun any => by
        have yes := present_iff.mpr any
        rw [fields] at yes
        cases yes
    | true =>
      rw [fields] at ok
      cases v : (merge d a.fields).valid with
      | true => rw [v] at ok; cases ok
      | false =>
        rw [v] at ok; cases ok
        exact .range (present_iff.mp fields) v

theorem wrong_kind {g} (a : Invalid d xs f) (b : Invalid d xs g) : f = g := by
  cases a with
  | missing no =>
    cases b with
    | missing => rfl
    | range yes => exact False.elim (no yes)
  | range yes =>
    cases b with
    | missing no => exact False.elim (no yes)
    | range => rfl

theorem mixed_hours (d : Duration) {h m : Int} (pos : 0 < h) (neg : m < 0) :
    (merge d [("minutes",.integer m),("hours",.integer h)]).valid = false := by
  apply Duration.mixed (a := m) (b := h) _ _ neg pos
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

end JsProof.Test262.TemporalDurationReject
