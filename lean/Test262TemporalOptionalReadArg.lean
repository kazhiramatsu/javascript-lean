import Test262TemporalOptionalCompute

/-!
A direct from call returns the object created during conversion. A member
call reads its method first. The PlainDate UTC wrapper points to the
actual inner bag, whose properties are then read in conversion order.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOptional
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Fixture Site Realm Live Ready)
open TemporalTypes (Bag Part Stored Clean Made Access)
open GeneratorMeta (key V ascii)
open TemporalText (Bound Fresh)
open TemporalRecord (other)

variable {S : Type}

open TemporalTypes (lookup Seen fields validDuration ToDuration)

inductive Argument (r : Realm) (w : World S) (s : Site) (j : ObjectId) (xs : Bag) :
    Payload → World S → Prop where
  | civil : arg s ≠ .duration → Civil (arg s) xs v → w.internal j = none →
      (arg s ≠ .time → Seen w j .calendar (TemporalTypes.lookup .calendar xs)) →
      Access w j xs (fields false (arg s)) .proceed →
      Fresh r w ⟨v,.utc⟩ t → Argument r w s j xs v t
  | duration : arg s = .duration → ToDuration r w xs j (s.op == .subtract) t →
      Argument r w s j xs (.duration (TemporalTypes.duration xs)) t

variable {r : Realm} {s : Site} {b : Option Fixture}
  {w u t z : World S} {i j k : ObjectId} {xs : Bag} {v : Payload} {out : ISO.Result}
  {strict : Bool}

theorem argument (held : Stored r xs j w) (clean : Clean r w)
    (ok : Converted s xs v) :
    ∃ t, Argument r w s j xs v t ∧ w.extendsHeap t := by
  have valid := ok.valid
  cases ok with
  | time h c =>
    obtain ⟨_,made,e⟩ := TemporalText.fresh r w (v := ⟨v,.utc⟩) valid
    exact ⟨_,.civil h c held.2 (fun _ => held.read clean .calendar)
      (TemporalTypes.access held clean c.numeric) made,e⟩
  | span h c =>
    obtain ⟨_,made,e⟩ := TemporalTypes.toDuration held clean c
    exact ⟨_,.duration h made,e⟩

theorem Argument.direct (step : Argument r w s j xs v t) (h : s.op = .fromString) :
    Fresh r w ⟨v,.utc⟩ t := by
  cases step with
  | civil _ _ _ _ _ fresh => exact fresh
  | duration _ d =>
    obtain ⟨_,_,_,k,u,cv,sign⟩ := d
    rw [h] at sign
    have same : t = u := sign
    exact same.symm ▸ (show Fresh r w ⟨.duration (TemporalTypes.duration xs),.utc⟩ u from
      ⟨k,cv.created,cv.state⟩)

open TemporalInvalid (MemberLookup Enters enters)
open TemporalLeap (zoned Wrapped wrapped)

inductive Receiver (r : Realm) (s : Site) (w : World S) (i j : ObjectId) :
    World S → Prop where
  | normal : s.op ≠ .toZonedDateTime → MemberLookup r s w i →
      Enters s w i [.object j] → Receiver r s w i j w
  | wrapped {t : World S} : s.op = .toZonedDateTime → s.family = .date → MemberLookup r s w i →
      t = w.push (zoned r (.object j)) none →
      Enters s t i [.object w.heap.nodes.length] → Wrapped t w.heap.nodes.length (.object j) →
      Receiver r s w i j t

theorem receive (j : ObjectId) (live : Live r s w) (ok : permitted s = true)
    (ready : Ready r w s.family i) (method : s.op.proto = true) :
    ∃ t, Receiver r s w i j t ∧ w.extendsHeap t := by
  have read := ready.method live method
  by_cases bag : s.op = .toZonedDateTime
  · have date : s.family = .date := by
      rw [permitted,bag] at ok
      exact eq_of_beq ok
    have ext := World.push_preserves w (zoned r (.object j)) none
    exact ⟨_,.wrapped bag date read rfl (enters (ready.preserved ext) _) (wrapped _ _ _),ext⟩
  · exact ⟨_,.normal bag read (enters ready _),World.unchanged _⟩

end JsProof.Test262.TemporalOptional
