import Test262TemporalSlotGuard
import ObjectTemporalProjection

/-!
The ordinary options bag is not the protected calendar object.
The former has a data property whose value is the latter. Other
date fields, including absent clock fields, use the same heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSlot
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open TemporalTypes (Bag Part)
open GeneratorMeta (V key ascii)
open TemporalRound (Held Created)
open TemporalInvalid (Op)

variable {S : Type} {r : Realm} {w u v t z : World S} {a b g h i j : ObjectId}
  {s : Site} {x : Payload} {strict : Bool}

inductive Fields where
  | date (year month day : Nat) (utc : Bool)
  | yearMonth (year month : Nat)
  | monthDay (code : Text) (day : Nat)
  deriving Lean.ToExpr, Repr

def Fields.props : Fields → Bag
  | .date y m d utc =>
    (if utc then [(.timeZone,.text (ascii "UTC"))] else []) ++
      [(.day,.int d),(.month,.int m),(.year,.int y)]
  | .yearMonth y m => [(.month,.int m),(.year,.int y)]
  | .monthDay code d => [(.day,.int d),(.monthCode,.text code)]

/-- The result is defined only for fields in range, with a round-trip
check for a month code. No overflow policy can change these values. -/
def Fields.raw : Fields → Family → Option Payload
  | .date y m d false,.date => some (.date ⟨y,m,d⟩)
  | .date y m d false,.dateTime => some (.dateTime ⟨y,m,d⟩ {})
  | .date y m d true,.zonedDateTime => do
    let v : Date := ⟨y,m,d⟩
    guard (v.dateTime {})
    return .zonedUTC (v.utc {})
  | .yearMonth y m,.yearMonth => some (.yearMonth ⟨y,m,1⟩)
  | .monthDay code d,.monthDay => do
    let 77::xs := code | none
    let (m,[]) ← ISO.two xs | none
    guard (decide (Projection.monthCode m = code))
    return .monthDay ⟨1972,m,d⟩
  | _,_ => none

def Fields.small : Fields → Bool
  | .date y m d _ => decide (y ≤ 9999 ∧ m ≤ 12 ∧ d ≤ 31)
  | .yearMonth y m => decide (y ≤ 9999 ∧ m ≤ 12)
  | .monthDay _ d => decide (d ≤ 31)

def Fields.convert (b : Fields) (f : Family) : Option Payload := do
  guard b.small
  let x ← b.raw f
  guard (decide (x.family = f ∧ calendar x = some iso) && x.valid)
  return x

structure Converted (b : Fields) (f : Family) (x : Payload) : Prop where
  bounded : b.small = true
  read : b.raw f = some x
  family : x.family = f
  calendarId : calendar x = some iso
  valid : x.valid = true

theorem converted {p : Fields} {f} (ok : p.convert f = some x) : Converted p f x := by
  unfold Fields.convert at ok
  obtain ⟨_,b,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨y,c,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨_,d,ok⟩ := GeneratorMeta.unpack ok
  cases ok
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded d)
  obtain ⟨fam,cal⟩ := of_decide_eq_true u
  exact ⟨GeneratorMeta.guarded b,c,fam,cal,v⟩

abbrev BagAt (r : Realm) (w : World S) (b : Fields) (i j : ObjectId) :=
  TemporalInfinity.Holds r w j b.props .calendar (.object i)

theorem allocate (w : World S) (r : Realm) (i : ObjectId) (b : Fields) :
    ∃ t j, w.heap.node j = none ∧ BagAt r t b i j ∧ w.extendsHeap t := by
  obtain ⟨a,n,absent,e⟩ := World.push_state w
    (TemporalInfinity.entry r b.props .calendar (.object i)) none
  exact ⟨_,_,a,⟨n,absent⟩,e⟩

structure Fetched (w : World S) (b : Fields) (i j g h : ObjectId) : Prop where
  bag : w.internal j = none
  data : TemporalInfinity.Read w j .calendar (.object i)
  fast : Guarded w i g h
  fields : ∀ k : Part, k ≠ .calendar →
    TemporalTypes.Seen w j k (TemporalTypes.lookup k b.props)

theorem fetched {p : Fields} (tag : Tagged r w x i g h) (clean : TemporalTypes.Clean r w)
    (bag : BagAt r w p i j) : Fetched w p i j g h :=
  ⟨bag.blank,bag.same,tag.distinguish,fun _ => bag.other clean⟩

end JsProof.Test262.TemporalSlot
