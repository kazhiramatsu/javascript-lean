import ObjectIntlTemporalWeekdayValue
import ObjectIntlTemporalLimitProjection

/-!
For the fresh dense parts array, filter retains the original references.
Read type in increasing order. A subsequent map or loop reads value on the
retained objects. The filter phase never needs to read that field.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalWeekday
open NumberSpan (Item textValue)
open Options (ascii field)
open DateFraction (inspect)
open ArrayJoin (item)
open TemporalWall (heap Binding bound)
open Values (Text)
open TemporalLimit (Query)

def selected (name : Text) (p : Item) := decide (p.kind = name)

def values (name : Text) : List Item → List Text
  | [] => []
  | p::ps =>
    if selected name p then p.value :: values name ps else values name ps

inductive Saved (h : Heap Unit) (pair : Bool) (name : Text) :
    Nat → List Item → List ObjectId → Prop
  | done : Saved h pair name i [] []
  | keep : Binding h pair i p → selected name p = true →
      Saved h pair name (i+1) ps ids → Saved h pair name i (p::ps) ((1+i)::ids)
  | skip : Binding h pair i p → selected name p = false →
      Saved h pair name (i+1) ps ids → Saved h pair name i (p::ps) ids

inductive ReadOut (h : Heap Unit) : List ObjectId → List Text → Prop
  | done : ReadOut h [] []
  | step : inspect h i (field "value") (textValue x) →
      ReadOut h rest xs → ReadOut h (i::rest) (x::xs)

theorem ReadOut.size {h ids xs} (run : ReadOut h ids xs) : ids.length = xs.length := by
  induction run with
  | done => rfl
  | step _ _ ih => exact congrArg Nat.succ ih

variable {ps : List Item}

theorem scanned (pair name) (small : ps.length ≤ Arrays.maxLength) (i : Nat)
    (rest : List Item) (suffix : ∀ j, item ps (i+j) = item rest j) :
    ∃ ids, Saved (heap pair ps) pair name i rest ids ∧
      ReadOut (heap pair ps) ids (values name rest) := by
  induction rest generalizing i with
  | nil => exact ⟨[],.done,.done⟩
  | cons p xs ih =>
    have hit : item ps i = some p := suffix 0
    obtain ⟨read,val⟩ := bound hit small pair
    have next : ∀ j, item ps (i+1+j) = item xs j := by
      intro j
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact suffix (j+1)
    obtain ⟨ids,a,b⟩ := ih _ next
    rw [values]
    cases yes : selected name p with
    | true => exact ⟨_,.keep read yes a,.step val b⟩
    | false => exact ⟨_,.skip read yes a,b⟩

def Filtered (ps : List Item) (name : Text) (xs : List Text) :=
  ∃ ids, Saved (heap true ps) true name 0 ps ids ∧ ids.length = xs.length ∧
    ReadOut (heap true ps) ids xs

theorem filtered (ok : ps.length ≤ Arrays.maxLength)
    (hit : values name ps = xs) : Filtered ps name xs := by
  obtain ⟨ids,a,b⟩ := scanned true name ok 0 ps (fun j => by rw [Nat.zero_add])
  rw [hit] at b
  exact ⟨ids,a,b.size,b⟩

def key (name : Text) : Query := ⟨name,none⟩

theorem firstField (name : Text) (ps : List Item) :
    TemporalLimit.find (key name) ps = (values name ps).head? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [TemporalLimit.find,values,TemporalLimit.accepts,selected,key]
    cases h : decide (p.kind = name) with
    | true => rfl
    | false => exact ih

end JsProof.Objects.Intl.TemporalWeekday
