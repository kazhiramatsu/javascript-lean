import ObjectTemporalCivilResolve

/-!
A year is a witness for the provider lookup. The month and day are
read back from the local day of a stored ISO value. The UTC clock
projection also checks the time retained by ZonedDateTime.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.Civil

structure View where
  year : Int
  month : Nat
  monthCode : String
  day : Option Nat
  time : Option Time
  era : Option Era
  deriving Repr, DecidableEq, Lean.ToExpr

def clockFor (k : CalendarYear.Kind) : Option Time :=
  match k with
  | .date | .yearMonth => none
  | .dateTime | .zoned => some CalendarYear.clock

def Place.view (p : Place) (s : System) (k : CalendarYear.Kind) (z : Year) : View :=
  ⟨p.year,p.month,(z.code p.month).text,if k = .yearMonth then none else some p.day,
    clockFor k,s.eras.read p⟩

def DateValue.read (v : DateValue) (s : System) (k : CalendarYear.Kind) : View :=
  v.place.view s k v.calendarYear

def decode (s : System) (k : CalendarYear.Kind) (y : Int) (v : Payload) : Option View := do
  let z ← s.plan y
  let (m,d) ← (CalendarYear.dayOf v).bind z.atDay
  return (Place.mk y m d).view s k z

def clockNs : Payload → Option Int
  | .zonedUTC ns => some (ns % nsPerDay)
  | .dateTime _ t => some t.ns
  | _ => none

theorem localClock (k : CalendarYear.Kind) (d : Date) :
    clockNs (k.make d) = (clockFor k).map (fun t => (↑t.ns : Int)) := by
  cases k
  · rfl
  · rfl
  · rfl
  · change some ((d.epochDays * nsPerDay + ↑CalendarYear.clock.ns) % nsPerDay) =
      some (↑CalendarYear.clock.ns : Int)
    rw [Int.add_comm,Int.add_mul_emod_self_right]
    rfl

variable {s : System} {k : CalendarYear.Kind} {f : Fields} {v : DateValue}

theorem Resolved.read (h : Resolved f s k v) :
    decode s k v.place.year (v.payload k) = some (v.read s k) ∧
    clockNs (v.payload k) = (v.read s k).time.map (fun t => (↑t.ns : Int)) := by
  refine ⟨?_, localClock k _⟩
  unfold decode
  rw [h.provider]
  change ((CalendarYear.dayOf (v.payload k)).bind v.calendarYear.atDay >>= fun t =>
    some ((Place.mk v.place.year t.1 t.2).view s k v.calendarYear)) = _
  rw [h.projection.inverse]
  rfl

theorem created {input : Fields} (ok : createDate s k input = some v) :
    let f := input.prepare s.eras k
    f.incomplete s.eras k = false ∧ Resolved f s k v := by
  unfold createDate at ok
  dsimp only at ok
  split at ok
  · contradiction
  · next h => exact ⟨Bool.eq_false_iff.mpr h,resolve ok⟩

inductive Changed (v : DateValue) (s : System) (k : CalendarYear.Kind)
    (input : Fields) : Completion → Prop where
  | noFields (h : (input.prepare s.eras k).supplied = false) : Changed v s k input .typeError
  | missing (h : (input.prepare s.eras k).supplied)
      (bad : ((v.fields k).merge s.eras (input.prepare s.eras k)).incomplete s.eras k) :
      Changed v s k input .typeError
  | returned (h : (input.prepare s.eras k).supplied)
      (ok : ((v.fields k).merge s.eras (input.prepare s.eras k)).incomplete s.eras k = false)
      (built : Resolved ((v.fields k).merge s.eras (input.prepare s.eras k)) s k x) :
      Changed v s k input (.normal x)

theorem changed {input : Fields} {c : Completion} (h : change v s k input = some c) :
    Changed v s k input c := by
  let extra := input.prepare s.eras k
  let f := (v.fields k).merge s.eras extra
  change (if !extra.supplied || f.incomplete s.eras k then some Completion.typeError
    else (f.build s k).map Completion.normal) = some c at h
  cases a : extra.supplied with
  | false =>
    rw [a] at h
    cases h
    exact .noFields a
  | true =>
    cases b : f.incomplete s.eras k with
    | true =>
      rw [a,b] at h
      cases h
      exact .missing a b
    | false =>
      rw [a,b] at h
      change (f.build s k).map Completion.normal = some c at h
      cases hc : f.build s k with
      | none => rw [hc] at h; contradiction
      | some result =>
        rw [hc] at h
        cases h
        exact .returned a b (resolve hc)

end JsProof.Objects.Temporal.Civil
