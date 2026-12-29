import ObjectTemporalCivilFields

/-!
ResolveFields with reject overflow for the four with methods. Type
errors are explicit completions. Unavailable calendar data or any
other unresolved field combination stops the proof attempt.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal.Civil


def consistent [DecidableEq α] (x : Option α) (y : α) : Bool :=
  match x with
  | some a => decide (a = y)
  | none => true

def Fields.resolveYear (f : Fields) (e : Eras) : Option Int := do
  match f.era, f.eraYear with
  | none,none => f.year
  | some a,some n =>
    let y ← e.toYear a n
    guard (consistent f.year y)
    return y
  | _,_ => none

def Fields.resolveMonth (f : Fields) (z : Year) : Option Nat := do
  match f.monthCode with
  | none => f.month
  | some code =>
    let m ← z.ordinal code
    guard (consistent f.month m)
    return m

def Fields.resolveDay (f : Fields) (k : CalendarYear.Kind) : Option Nat :=
  if k = .yearMonth then some 1 else f.day

structure DateValue where
  place : Place
  calendarYear : Year
  deriving Repr, DecidableEq, Lean.ToExpr

def DateValue.payload (v : DateValue) (k : CalendarYear.Kind) : Payload :=
  k.make (v.place.date v.calendarYear)

def DateValue.fields (v : DateValue) (k : CalendarYear.Kind) : Fields :=
  v.place.fields k v.calendarYear

def Fields.propose (f : Fields) (s : System) (k : CalendarYear.Kind) : Option DateValue := do
  let y ← f.resolveYear s.eras
  let z ← s.plan y
  let m ← f.resolveMonth z
  let d ← f.resolveDay k
  return ⟨⟨y,m,d⟩,z⟩

def Fields.valid (f : Fields) (k : CalendarYear.Kind) (v : DateValue) : Bool :=
  let p := v.place
  let z := v.calendarYear
  consistent f.year p.year && (consistent f.month p.month &&
    (consistent f.monthCode (z.code p.month) && p.valid k z))

def Fields.build (f : Fields) (s : System) (k : CalendarYear.Kind) : Option DateValue :=
  match f.propose s k with
  | some v => if f.valid k v then some v else none
  | none => none

structure Resolved (f : Fields) (s : System) (k : CalendarYear.Kind) (v : DateValue) : Prop where
  year : f.resolveYear s.eras = some v.place.year
  provider : s.plan v.place.year = some v.calendarYear
  ordinal : f.resolveMonth v.calendarYear = some v.place.month
  day : f.resolveDay k = some v.place.day
  arithmetic : consistent f.year v.place.year
  month : consistent f.month v.place.month
  code : consistent f.monthCode (v.calendarYear.code v.place.month)
  projection : Located v.place v.calendarYear k (v.payload k)

private theorem unbind {x : Option α} {cont : α → Option β} {v : β}
    (h : (x >>= cont) = some v) : ∃ t, x = some t ∧ cont t = some v := by
  cases x with
  | none => contradiction
  | some t => exact ⟨t,rfl,h⟩

theorem resolve {f : Fields} {s : System} {k : CalendarYear.Kind} {v : DateValue}
    (hit : f.build s k = some v) : Resolved f s k v := by
  unfold Fields.build at hit
  cases hp : f.propose s k with
  | none => rw [hp] at hit; contradiction
  | some a =>
    rw [hp] at hit
    change (if f.valid k a then some a else none) = some v at hit
    split at hit
    · next ok =>
      cases hit
      obtain ⟨y,more⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨m,more⟩ := Bool.and_eq_true_iff.mp more
      obtain ⟨c,fit⟩ := Bool.and_eq_true_iff.mp more
      unfold Fields.propose at hp
      obtain ⟨yr,yy,hp⟩ := unbind hp
      obtain ⟨z,zz,hp⟩ := unbind hp
      obtain ⟨mo,mm,hp⟩ := unbind hp
      obtain ⟨day,dd,hp⟩ := unbind hp
      cases hp
      exact ⟨yy,zz,mm,dd,y,m,c,located fit⟩
    · contradiction

inductive Completion where
  | normal (v : DateValue)
  | typeError
  deriving Repr, DecidableEq, Lean.ToExpr

def createDate (s : System) (k : CalendarYear.Kind) (input : Fields) : Option DateValue :=
  let f := input.prepare s.eras k
  if f.incomplete s.eras k then none else f.build s k

def change (v : DateValue) (s : System) (k : CalendarYear.Kind) (input : Fields) : Option Completion :=
  let extra := input.prepare s.eras k
  let f := (v.fields k).merge s.eras extra
  if !extra.supplied || f.incomplete s.eras k then some .typeError
  else (f.build s k).map .normal

end JsProof.Objects.Temporal.Civil
