import ObjectTemporalGuard
import ObjectTemporalPayload

/-!
A partial, successful ISO conversion. The zone identity is kept
alongside the payload: UTC and +00:00 agree as offsets and are distinct
identifiers. Plain values ignore offset arithmetic. An Instant subtracts
the exact signed offset from the wall clock.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal.ISO
open Values

def target : Family → Option Goal
  | .instant => some .instant
  | .date | .dateTime => some .dateTime
  | .yearMonth => some .yearMonth
  | .monthDay => some .monthDay
  | .time => some .time
  | .zonedDateTime => some .zonedDateTime
  | .duration => none

structure Reading where
  payload : Payload
  zone : Zone := .utc
  deriving Repr, Lean.ToExpr

def Offset.value : Offset → Int
  | .absent | .utc => 0
  | .numeric n => n

def encode (f : Fields) (a : Tags) : Family → Option Reading
  | .instant => do
    let d ← f.date
    let t ← f.time
    return ⟨.instant (d.utc t - f.offset.value),.utc⟩
  | .time => do return ⟨.time (← f.time),.utc⟩
  | .date => do
    guard a.iso
    return ⟨.date (← f.date),.utc⟩
  | .dateTime => do
    guard a.iso
    return ⟨.dateTime (← f.date) (f.time.getD {}),.utc⟩
  | .yearMonth => do
    guard a.iso
    let d ← f.date
    guard d.yearMonth
    return ⟨.yearMonth {d with day := 1},.utc⟩
  | .monthDay => do
    guard a.iso
    let d ← f.date
    return ⟨.monthDay {d with year := 1972},.utc⟩
  | .zonedDateTime => do
    guard (a.iso && decide (f.offset.value = 0))
    let zone ← zeroZone (← a.zone)
    let d ← f.date
    return ⟨.zonedUTC (d.utc (f.time.getD {})),zone⟩
  | .duration => none

/-- Each stage is a necessary check. None is outside this successful
    sublanguage and makes no claim about the exception class. -/
def convert (family : Family) (src : Text) : Option Reading :=
  match target family with
  | none => none
  | some g =>
    match inspectFor g src with
    | .error _ => none
    | .ok _ =>
      match fields g (src.takeWhile (· != 91)),tags {} .date src with
      | some f,some a =>
        if f.complete g then
          match encode f a family with
          | some result =>
            if result.payload.family = family ∧ result.payload.valid = true then some result else none
          | none => none
        else none
      | _,_ => none

structure Parsed (family : Family) (src : Text) (result : Reading) : Prop where
  input : ∃ g state f a, target family = some g ∧ inspectFor g src = .ok state ∧
    fields g (src.takeWhile (· != 91)) = some f ∧ tags {} .date src = some a ∧
    f.complete g = true ∧ encode f a family = some result
  brand : result.payload.family = family
  valid : result.payload.valid = true

variable {family : Family} {src : Text} {result : Reading}

theorem parsed (ok : convert family src = some result) : Parsed family src result := by
  unfold convert at ok
  split at ok <;> try cases ok
  next g goal =>
    split at ok <;> try cases ok
    next state accepted =>
      split at ok <;> try cases ok
      next f a dateHit tagsHit =>
        split at ok <;> try cases ok
        next complete =>
          split at ok <;> try cases ok
          next answer encoded =>
            split at ok <;> try cases ok
            next valid =>
              exact ⟨⟨_,_,_,_,goal,accepted,dateHit,tagsHit,complete,encoded⟩,valid.1,valid.2⟩

theorem Parsed.run (h : Parsed family src result) : convert family src = some result := by
  obtain ⟨⟨g,state,f,a,goal,accepted,dateHit,tagsHit,complete,encoded⟩,brand,valid⟩ := h
  simp only [convert,goal,accepted,dateHit,tagsHit,complete,ite_true,encoded,brand,valid,and_self]

theorem Parsed.unique {other : Reading} (a : Parsed family src result) (b : Parsed family src other) :
    result = other := Option.some.inj (a.run.symm.trans b.run)

theorem disjoint {g} (goal : target family = some g) (bad : Blocked g src) :
    ¬ Parsed family src result := by
  intro parsed
  obtain ⟨_,_,_,_,targetHit,ok,_⟩ := parsed.input
  obtain ⟨_,hit,_⟩ := bad
  rw [Option.some.inj (targetHit.symm.trans goal),hit] at ok
  cases ok

theorem elapsed {d : Date} {t : Time} {off : Offset} {a : Tags} :
    encode ⟨some d,some t,off⟩ a .instant =
      some ⟨.instant (d.utc t - off.value),.utc⟩ := rfl

theorem ignored_calendar (f : Fields) (a b : Tags) :
    encode f a .instant = encode f b .instant ∧ encode f a .time = encode f b .time :=
  ⟨rfl,rfl⟩

theorem plain_offset (d : Date) (t : Time) (a : Tags) (x y : Offset) :
    encode ⟨some d,some t,x⟩ a .dateTime = encode ⟨some d,some t,y⟩ a .dateTime := rfl

end JsProof.Objects.Temporal.ISO
