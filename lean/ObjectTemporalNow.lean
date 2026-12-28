import ObjectTemporalPayload
import ObjectLineage

/-!
Temporal.Now in a UTC realm. An instant needs no civil conversion.
For the three local ISO projections the host supplies civil fields
together with their validity and an exact round trip to the same epoch.
Each call can receive a different reading, including a previous instant.
-/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Now

structure Reading where
  ns : Int
  legal : validInstant ns = true

structure Civil extends Reading where
  date : Date
  time : Time
  validDate : date.date = true
  validTime : time.valid = true
  validPair : date.dateTime time = true
  exactUTC : date.utc time = ns

def epoch : Civil where
  ns := 0
  legal := by decide
  date := ⟨1970,1,1⟩
  time := {}
  validDate := by decide
  validTime := by decide
  validPair := by decide
  exactUTC := Temporal.epoch

inductive Kind where
  | instant | plainDate | plainTime | plainDateTime | zonedDateTime
  deriving DecidableEq, Lean.ToExpr

def Kind.name : Kind → String
  | .instant => "instant" | .plainDate => "plainDateISO" | .plainTime => "plainTimeISO"
  | .plainDateTime => "plainDateTimeISO" | .zonedDateTime => "zonedDateTimeISO"

def Kind.family : Kind → Family
  | .instant => .instant | .plainDate => .date | .plainTime => .time
  | .plainDateTime => .dateTime | .zonedDateTime => .zonedDateTime

def Sample : Kind → Type
  | .instant | .zonedDateTime => Reading
  | _ => Civil

def payload : (k : Kind) → Sample k → Payload
  | .instant, s => .instant s.ns
  | .plainDate, s => .date s.date
  | .plainTime, s => .time s.time
  | .plainDateTime, s => .dateTime s.date s.time
  | .zonedDateTime, s => .zonedUTC s.ns

theorem facts (k : Kind) (x : Sample k) :
    (payload k x).family = k.family ∧ (payload k x).valid = true := by
  cases k with
  | instant | zonedDateTime => exact ⟨rfl,x.legal⟩
  | plainDate => exact ⟨rfl,x.validDate⟩
  | plainTime => exact ⟨rfl,x.validTime⟩
  | plainDateTime => exact ⟨rfl,x.validPair⟩

variable {S : Type} {w t : World S} {p : Family → ObjectId} {k : Kind} {x : Sample k} {i : ObjectId}

def Obtained (w : World S) (p : Family → ObjectId) (k : Kind) (x : Sample k)
    (i : ObjectId) (t : World S) :=
  w.create p (payload k x) = some (i,t) ∧ w.Created p (payload k x) i t

theorem allocate (w : World S) (p : Family → ObjectId) (k : Kind) (x : Sample k) :
    ∃ i t, Obtained w p k x i t :=
  World.created w p (facts k x).2

theorem Obtained.prototype (ok : Obtained w p k x i t) :
    t.heap.node i = some {prototype := some (p k.family)} := by
  have node := ok.2.2.2.1
  rw [(facts k x).1] at node
  exact node

theorem Obtained.member (ok : Obtained w p k x i t) :
    Lineage.contains t.heap i (p k.family) = some true := by
  have hit := ok.1
  rw [World.create,ite_eq_left (facts k x).2] at hit
  cases hit
  rw [Lineage.contains,ok.prototype]
  change Prototypes.walk _ _ (some (p k.family)) (w.heap.nodes ++ [_]).length = _
  rw [List.length_append]
  exact ite_eq_left rfl

theorem Obtained.query (ok : Obtained w p k x i t) (r : Boxing.Realm S) :
    Lineage.objectGet r t.heap (.object i) =
      some (.normal (.object (p k.family)),t.heap) ∧
    Lineage.contains t.heap i (p k.family) = some true := by
  refine ⟨?_,ok.member⟩
  rw [Lineage.object_agrees]
  exact Lineage.direct_iff.mpr ⟨_,ok.prototype,rfl⟩

theorem distinct (w : World S) (p : Family → ObjectId) (k : Kind) (a b : Sample k) :
    ∃ i t j u, Obtained w p k a i t ∧ Obtained t p k b j u ∧ i ≠ j ∧
      u.internal i = some (payload k a) ∧ u.internal j = some (payload k b) := by
  obtain ⟨i,t,left⟩ := allocate w p k a
  obtain ⟨j,u,right⟩ := allocate t p k b
  have preserved := right.2.2.2.2.2.2.2.2 i _ left.prototype
  refine ⟨i,t,j,u,left,right,?_,preserved.2.trans left.2.2.2.2.1,right.2.2.2.2.1⟩
  intro same
  have node := left.prototype
  rw [same,right.2.2.1] at node
  cases node

end JsProof.Objects.Temporal.Now
