import Test262TemporalPairDay

/-!
Resolve both references against the declaration store. Each expected
duration is checked with its own largest unit. A pair is useful only
when both calls succeed, including in reverse order across an era.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPair
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready Entry)
open TemporalBoundary (num)
open GeneratorMeta (ascii)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


open TemporalMatrix (allowed scope)
open TemporalMove (storedDate)
open TemporalDistance (evaluate)

def ready (p : Program) :=
  p.declarations.all allowed && TemporalMove.separated (scope p.declarations) &&
    decide (p.entries.length ≤ Arrays.maxLength) && !p.entries.isEmpty

def Row.check (c : Context) (st : Store) (q : Row) : Bool :=
  match storedDate st q.first,storedDate st q.second with
  | some a,some b =>
    (evaluate c a b (q.years.call year)).isSome &&
    (evaluate c a b (q.months.call month)).isSome && safe c a b
  | _,_ => false

def verify (c : Context) (p : Program) : Bool :=
  ready p && match TemporalMove.run c {} p.declarations with
  | some st => p.entries.all (Row.check c st)
  | none => false

def candidate (body : String) : Bool := Id.run do
  let some c := TemporalDistance.context body | return false
  let some xs := chunks c body | return false
  let some p := assemble (xs.toList.map Prod.snd) | return false
  return verify c p

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Sample} {q : Row}
  {strict : Bool} {p : Program}

def Good (c : Context) (q : Row) (a b : DateValue) :=
  (∃ d, evaluate c a b (q.years.call year) = some d) ∧
  (∃ d, evaluate c a b (q.months.call month) = some d) ∧ safe c a b

theorem defined {d : Option Amount} (ok : d.isSome) : ∃ x, d = some x := by
  cases d with
  | none => contradiction
  | some x => exact ⟨x,rfl⟩

theorem row (ok : Row.check c st q) :
    ∃ v z, storedDate st q.first = some v ∧ storedDate st q.second = some z ∧ Good c q v z := by
  unfold Row.check at ok
  split at ok
  · next v z h g =>
    obtain ⟨both,checked⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨v,z,h,g,defined a,defined b,checked⟩
  · contradiction

end JsProof.Test262.TemporalPair
