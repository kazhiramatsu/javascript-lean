import ObjectDateDisplay
import ObjectTemporalDigits

/-!
A separate legacy parser for English dates emitted by a UTC host.
It only reads four-digit years. The local display has a 33-unit
prefix ending in GMT+0000. An optional name follows that prefix.
Use of this parser for Date.parse is an explicit host condition.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Objects.Dates.English
open Values (Text Number)
open Temporal.ISO (two digits)
open Display (Style)

structure Fields where
  weekday : Text
  date : Temporal.Date
  time : Temporal.Time

def month (abbreviation : Text) : Option Nat :=
  (List.range 12).map (· + 1) |>.find? (fun m => decide (Display.month m = some abbreviation))

def clock (s : Text) : Option (Temporal.Time × Text) := do
  let (h,58::s) ← two s | none
  let (m,58::s) ← two s | none
  let (sec,32::71::77::84::tail) ← two s | none
  return ({hour := h,minute := m,second := sec},tail)

def universal : Text → Option Fields
  | a::b::c::44::32::s => do
    let (d,32::p::q::r::32::s) ← two s | none
    let m ← month [p,q,r]
    let (y,32::s) ← digits 4 0 s | none
    let (t,[]) ← clock s | none
    return ⟨[a,b,c],⟨y,m,d⟩,t⟩
  | _ => none

def localFields : Text → Option Fields
  | a::b::c::32::p::q::r::32::s => do
    let m ← month [p,q,r]
    let (d,32::s) ← two s | none
    let (y,32::s) ← digits 4 0 s | none
    let (t,[43,48,48,48,48]) ← clock s | none
    return ⟨[a,b,c],⟨y,m,d⟩,t⟩
  | _ => none

def read : Style → Text → Option Fields
  | .universal,s => universal s
  | .full,s => localFields (s.take 33)
  | _,_ => none

def Fields.ms (f : Fields) : Int :=
  f.date.epochDays * dayMs +
    ((f.time.hour * 3600 + f.time.minute * 60 + f.time.second) * 1000 : Nat)

abbrev Valid (f : Fields) : Prop :=
  f.date.valid = true ∧ f.time.valid = true ∧
    Display.weekday ((f.date.epochDays+4) % 7).toNat = some f.weekday ∧
    -limit ≤ f.ms ∧ f.ms ≤ limit

def parse (m : Style) (s : Text) : Option Int := do
  let f ← read m s
  if Valid f then some f.ms else none

def Parsed (m : Style) (s : Text) (n : Int) := ∃ f, read m s = some f ∧ Valid f ∧ f.ms = n

theorem parse_iff {m s n} : parse m s = some n ↔ Parsed m s n := by
  constructor
  · intro ok
    unfold parse at ok
    obtain ⟨f,seen,ok⟩ := Assign.bind_some_iff.mp ok
    by_cases valid : Valid f
    · rw [ite_eq_left valid] at ok
      exact ⟨_,seen,valid,Option.some.inj ok⟩
    · rw [ite_eq_right valid] at ok; cases ok
  · rintro ⟨f,seen,valid,rfl⟩
    rw [parse,seen]
    change (if Valid f then some f.ms else none) = _
    rw [ite_eq_left valid]

theorem local_tail {a b : Text} (same : a.take 33 = b.take 33) :
    parse .full a = parse .full b := by
  rw [parse,parse,read,read,same]

end JsProof.Objects.Dates.English
