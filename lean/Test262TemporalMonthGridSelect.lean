import Test262TemporalMonthGridBuild

/-!
Recover both object identities at the assertion. For an ordinary pair the receiver is the one stored in the array. For a UTC conversion the message still formats the original PlainDateTime.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthGrid
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalAccessor (Site Realm Source Live Converted Obtained)
open TemporalWeekGrid (Home Extra Receiver)
open TemporalLex (Reader take word)
open GeneratorMeta (key V ascii)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalWeekGrid (Origin project projected)
open Projection (Scalar)
variable {S : Type} {w u t z : World S} {i j d k : ObjectId} {s : Site} {r : Realm}
  {e : Extra} {a : Row} {v y : Payload} {strict : Bool} {p : Program}

open TemporalWeekGrid (Before before)

def Select (strict : Bool) (r : Realm) (e : Extra) (c : Cell) (w t : World S)
    (i j : ObjectId) :=
  if c.row.early then t = w ∧ i = c.receiver ∧ j = i
  else ∃ u,
    Before strict r e c.row.observation.receiver c.original w u ∧
    (if c.row.utc then TemporalWeekGrid.Projected strict r e c.row.source c.original w u j
      else j = i) ∧
    u.create r.proto c.actual = some (i,t) ∧ World.Created u r.proto c.actual i t

structure Selected (strict : Bool) (r : Realm) (e : Extra) (s : Site) (c : Cell)
    (w t : World S) (i j : ObjectId) : Prop where
  run : Select strict r e c w t i j
  display : t.internal j = some c.original
  getter : t.internal i = some c.actual
  value : Obtained r s t i c.row.observation.expected
  ext : w.extendsHeap t

variable {c : Cell}

theorem sameOrigin (h : Origin false v y) : y = v := by cases h; rfl

theorem select (strict : Bool) (home : Home r e s w) (ready : Ready r s w c) :
    ∃ t i j, Selected strict r e s c w t i j := by
  have ok := ready.valid
  have eq : c.row.observation.receiver.family = s.family := congrArg Site.family ok.site
  have fam := (Origin.family (x := c.row.observation.receiver) ok.origin ok.converted).trans eq
  cases early : c.row.early with
  | true =>
    obtain ⟨u,made⟩ := ready.saved early
    have eqv := (ok.direct early).1
    have display := made.2.2.2.1
    rw [← eqv] at made
    refine ⟨w,c.receiver,c.receiver,?_,display,made.2.2.2.1,
      TemporalAccessor.obtained home.live made fam ok.read,World.unchanged _⟩
    rw [Select,early]
    exact ⟨rfl,rfl,rfl⟩
  | false =>
    obtain ⟨u,prev,wu⟩ := before strict home (x := c.row.observation.receiver)
      ok.converted ok.origin eq
    obtain ⟨i,t,create,made⟩ := World.created u r.proto ok.allowed
    have ut := made.2.2.2.2.2.2
    have wt := World.append wu ut
    have got := TemporalAccessor.obtained (home.live.later wt) made fam ok.read
    have slot := made.2.2.2.1
    cases zone : c.row.utc with
    | false =>
      have orig := ok.origin
      rw [zone] at orig
      have eqv : c.actual = c.original := sameOrigin orig
      refine ⟨t,i,i,?_,slot.trans (congrArg some eqv),slot,got,wt⟩
      rw [Select,early]
      refine ⟨u,prev,?_,create,made⟩
      rw [zone]; rfl
    | true =>
      have first := prev
      change (if c.row.utc then ∃ j, TemporalWeekGrid.Projected strict r e c.row.source
        c.original w u j else _) at first
      rw [zone,ite_eq_left rfl] at first
      obtain ⟨j,plain⟩ := first
      have old := (ut.2 _ _ plain.made.2.2.1).2.trans plain.made.2.2.2.1
      refine ⟨t,i,j,?_,old,slot,got,wt⟩
      rw [Select,early]
      refine ⟨u,prev,?_,create,made⟩
      rw [zone]; exact plain

end JsProof.Test262.TemporalMonthGrid
