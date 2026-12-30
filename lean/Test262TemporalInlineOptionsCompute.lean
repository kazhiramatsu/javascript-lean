import Test262TemporalInlineOptionsFactory

/-!
Calculate the result before inspecting any assertion. Duration comparisons
use integer nanoseconds only for fixed-length units. A PlainDateTime in UTC
uses the local date and time as its exact epoch coordinate.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInlineOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live Fixture)
open TemporalTypes (Part Atom Stored Clean Bag)
open TemporalDefault (Expect Slot Amount)
open Constrain (Form)
open GeneratorMeta (ascii)
open TemporalTypes (scan admissible order validDuration duration)
open TemporalDefault (dateKeys patch initial)
open Constrain (finish Returned returned_iff)

def source (x : Input) (op : TemporalInvalid.Op) (b : Bag) : Option TemporalDefault.Source :=
  let instance_ : Fixture := ⟨"instance",x⟩
  match op with
  | .withFields => some (.update instance_ (some b))
  | .add => some (.change instance_ false (.record b))
  | .subtract => some (.change instance_ true (.record b))
  | _ => none

def zone (x : Input) : Option Payload := do
  let .dateTime d t ← x.evaluate | none
  finish .zonedDateTime ⟨d,t⟩

def span (xs : Bag) :=
  let d := TemporalTypes.duration xs
  validDuration xs false && decide (d.years = 0 ∧ d.months = 0 ∧ d.weeks = 0)

def orderOf (a b : Bag) : Int :=
  let v := (TemporalTypes.duration a).normalized
  let w := (TemporalTypes.duration b).normalized
  if v < w then -1 else if w < v then 1 else 0

def calculate : Subject → Arguments → Option Outcome
  | .factory f,.literal xs => (factory f xs).map .fresh
  | .member x op,.literal xs => do
    let src ← source x op xs
    return .fresh (← TemporalDefault.compute none src)
  | .member x .toZonedDateTime,.utc => (zone x).map .fresh
  | .compare,.durations a b =>
    if span a && span b then some (.number (orderOf a b)) else none
  | _,_ => none

def matchesResult : Outcome → Expected → Bool
  | .fresh v,.date test => TemporalDefault.agrees v test
  | .number n,.integer m => (Literal.integer m).safe && decide (n = m)
  | _,_ => false

def validRow (s : Subject) (helper : Bool) (z : Row) :=
  decide (z.expected.helper = helper) &&
    (calculate s z.args).any (fun o => matchesResult o z.expected)

def check (helper : Bool) (p : Program) :=
  p.subject.site.target.admitted && TemporalDefault.present p.subject.initial &&
    decide (p.first.options = .empty ∧ p.second.options = .arrow) &&
    validRow p.subject helper p.first && validRow p.subject helper p.second

end JsProof.Test262.TemporalInlineOptions
