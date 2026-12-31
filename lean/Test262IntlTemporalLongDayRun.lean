import Test262IntlTemporalLongDayRead

/-!
Preserve the calendar and brand of each successful from result. The
comparison chain runs with the same chosen weekday table as the Date
baseline. The date offset precondition is local to the instant used.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalLongDay
open Values (Text Number)
open Objects


open Intl.TemporalLongDay
open Intl.Options (ascii)

open Temporal (World Family)
open Intl.TemporalWeekday (longNames)
open Intl.DateAccess (Received Visited)
open Intl.DatePrimitive (converted)


def Created (k : Case) :=
  ∀ proto : Family → ObjectId, ∀ w : World Unit, ∃ i t,
    w.Created proto (payload k) i t ∧ t.internal i = some (payload k)

theorem created (k) : Created k := by
  intro proto w
  obtain ⟨i,t,_,fresh⟩ := World.created w proto (valid k).1
  exact ⟨i,t,fresh,fresh.2.2.2.1⟩

structure Agreement (f : Nat → Text) (k : Case) (s : Text) : Prop where
  parsed : Temporal.ISO.Parsed k.family s ⟨payload k,.utc⟩
  branded : (payload k).family = k.family
  fresh : Created k
  adjusted : observed (payload k) = some (reading k)
  value : f (index (reading k)) = f baseline

inductive All (f : Nat → Text) : List (Case × Text) → Prop where
  | done : All f []
  | more {x xs s} : Agreement f x s → All f xs → All f ((x,s)::xs)

def sequence := cases.map (fun k => (k,input k))

theorem complete (f) : All f sequence := by
  have call (k) : Agreement f k (input k) :=
    ⟨parses k,(valid k).2,created k,adjusted k,dateMatch f k⟩
  exact .more (call .dateTime) (.more (call .date) (.more (call .instant) .done))

def verify (p : Program) :=
  decide (p.first = plain) && decide (p.fields = checks) && decide (p.calls = sequence)

structure Passed (p : Program) : Prop where
  ordinary : Visited requests
  receiver : ∀ proto f h, Received proto f h
  guard : Exhausted witness 1 0 p.fields
  date : Legacy 0 p.first ms
  normalized : Dates.Canonical.Parsed (p.first ++ [90]) (.finite ms)
  conversion : ∀ codec, Intl.Endpoints.Converted .date (Intl.DatePrimitive.ops ms codec)
    Intl.DatePrimitive.heap (.object 0) (.normal (.instant (.ofInt ms)),Intl.DatePrimitive.heap)
  count : p.calls.length = 3
  binding : p.calls = sequence
  same : ∀ f, All f p.calls
  exampleName : spelling baseline = ascii "Thursday"

theorem verified {p : Program} (yes : verify p = true) : Passed p := by
  rcases p with ⟨s,fields,calls⟩
  unfold verify at yes
  obtain ⟨first,last⟩ := (Bool.and_eq_true _ _).mp yes
  obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp first
  have a' : s = plain := of_decide_eq_true a
  have b' : fields = checks := of_decide_eq_true b
  have c' : calls = sequence := of_decide_eq_true last
  subst s fields calls
  exact ⟨Intl.DateAccess.visited _,Intl.DateAccess.received,live,interpreted,canonical,
    converted ms,rfl,rfl,complete,thursday.2⟩

end JsProof.Test262.IntlTemporalLongDay
