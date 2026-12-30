import Test262TemporalComposeEventsPlan

/-!
Turn a complete time record into the replacement clock on a date,
date-time or UTC zoned instant. The ISO month-day and year-month paths
supply just one missing field. A direct UTC conversion instead observes
only disambiguation and uses the original civil date and time.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalComposeEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open TemporalFieldEvents (numeric Converted converted computed Resolved resolved accesses
  Fresh)
open TemporalBagEvents.Read (binding clear compare empty bag array)

def join (v : Payload) (b : Bag) (zone : Bool) : Option Payload := do
  let t ← computed .time false b
  let .value r ← ISO.joinTime zone ⟨v,.utc⟩ ⟨t,.utc⟩ | none
  guard r.payload.valid
  return r.payload

structure Joined (v : Payload) (b : Bag) (zone : Bool) (out : Payload) : Prop where
  clock : ∃ t tz, Resolved .time false b t ∧
    ISO.joinTime zone ⟨v,.utc⟩ ⟨t,.utc⟩ = some (.value ⟨out,tz⟩)
  valid : out.valid = true

theorem joined {v b zone out} (h : join v b zone = some out) : Joined v b zone out := by
  obtain ⟨t,read,h⟩ := Exact.next h
  obtain ⟨r,result,h⟩ := Exact.next h
  cases r with
  | value recd =>
    cases recd with
    | mk x tz =>
      dsimp only at h
      obtain ⟨_,ok,h⟩ := Exact.next h
      cases h
      exact ⟨⟨_,_,resolved read,result⟩,GeneratorMeta.guarded ok⟩
  | _ => cases h

def complete (v : Payload) (b : Bag) (k : Part) : Option Payload := do
  let a ← Constrain.toCivil v
  let fields ← numeric b [k]
  Constrain.finish .date (TemporalDefault.patch fields a)

def Completed (v : Payload) (b : Bag) (k : Part) (out : Payload) :=
  ∃ a fields, Constrain.toCivil v = some a ∧ Converted b [k] fields ∧
    Constrain.Returned .date (TemporalDefault.patch fields a) out

theorem completed {v b k out} (ok : complete v b k = some out) : Completed v b k out := by
  obtain ⟨a,rec,ok⟩ := Exact.next ok
  obtain ⟨xs,fields,finish⟩ := Exact.next ok
  exact ⟨a,xs,rec,converted fields,Constrain.returned_iff.mp finish⟩

def inUTC (v : Payload) (b : Bag) : Option Payload := do
  let .text s := b.fetch (ascii "disambiguation") | none
  guard (s = ascii "compatible")
  Constrain.finish .zonedDateTime (← Constrain.toCivil v)

def Zoned (v : Payload) (b : Bag) (out : Payload) :=
  Options.readOrder .interpret .dateTime = some [.get .disambiguation] ∧
  b.fetch (ascii "disambiguation") = .text (ascii "compatible") ∧
  ∃ a, Constrain.toCivil v = some a ∧ Constrain.Returned .zonedDateTime a out

theorem zoned {v b out} (ok : inUTC v b = some out) : Zoned v b out := by
  unfold inUTC at ok
  cases hit : b.fetch (ascii "disambiguation") <;> rw [hit] at ok <;> try cases ok
  case text s =>
    dsimp only at ok
    obtain ⟨_,good,ok⟩ := Exact.next ok
    obtain ⟨a,rec,done⟩ := Exact.next ok
    unfold guard at good
    split at good
    · rename_i eq
      rw [eq] at hit
      exact ⟨rfl,hit,_,rec,Constrain.returned_iff.mp done⟩
    · cases good

end JsProof.Test262.TemporalComposeEvents
