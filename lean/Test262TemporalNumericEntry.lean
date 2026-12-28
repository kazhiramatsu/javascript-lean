import Test262TemporalNumericProgram
import ObjectTemporalBounds

/-!
For an explicit time-zone bag the UTC lookup and validation must
succeed before plainTime can be read. Other receiver and comparison
forms use the shared value-parametric call entry.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalNumeric
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)

variable {S : Type} {r : Realm} {w u t : World S} {x : V} {p : Program}
  {s : Site} {e : TypeErrorInfo} {i : ObjectId} {a : Attempt}
  {b : Option Fixture} {strict : Bool}
open IntrinsicOwn (Reads)
open GeneratorMeta (str)

def bag (r : Realm) (x : V) : Object :=
  let o := ({prototype := some r.objectProto} : Object).put (key "plainTime") (.fresh x)
  o.put (key "timeZone") (.fresh (str "UTC"))

inductive ReadTime (w : World S) (j : ObjectId) (x : V) : Prop where
  | utc : Reads w.heap j (key "timeZone") (str "UTC") →
      ISO.Bounds.zoneKey (ascii "UTC") = some none →
      Reads w.heap j (key "plainTime") x → ReadTime w j x

theorem readTime (r : Realm) (w : World S) (x : V) :
    ReadTime (w.push (bag r x) none) w.heap.nodes.length x := by
  have node := (World.push_state w (bag r x) none).2.1
  apply ReadTime.utc
  · exact IntrinsicOwn.reads (w := true) (e := true) (c := true) node (Object.own_put _ _ _)
  · rfl
  · apply IntrinsicOwn.reads (w := true) (e := true) (c := true) node
    have ne : key "plainTime" ≠ key "timeZone" := by decide
    unfold bag
    rw [Object.own_put_other _ ne,Object.own_put]
    rfl

inductive Entry (r : Realm) (s : Site) (w : World S) (i : ObjectId) (x : V) :
    Attempt → World S → Prop where
  | regular {step z} : TemporalCalendar.Entry r s w i x step z → Entry r s w i x step z
  | time {z : World S} : s.op = .toZonedDateTime → s.family = .date →
      TemporalInvalid.MemberLookup r s w i → z = w.push (bag r x) none →
      TemporalInvalid.Enters s z i [.object w.heap.nodes.length] →
      ReadTime z w.heap.nodes.length x → Entry r s w i x .plainTimeBag z

theorem entry (live : TemporalInvalid.Live r s w) (shared : Shared r w s b i)
    (ok : legal s b a = true) (x : V) : ∃ t, Entry r s w i x a t ∧ w.extendsHeap t := by
  have split : a = .plainTimeBag ∨ TemporalCalendar.legal s b a = true := by
    cases a <;> first | exact .inl rfl | exact .inr ok
  rcases split with isBag | standard
  · subst a
    rw [legal,Attempt.admitted,Bool.and_eq_true,decide_eq_true_eq] at ok
    have ready := shared ok.2
    have method : s.op.proto = true := by rw [ok.1.1]; rfl
    have ext := World.push_preserves w (bag r x) none
    exact ⟨_,.time ok.1.1 ok.1.2 (ready.method live method) rfl
      (TemporalInvalid.enters (ready.preserved ext) _) (readTime _ _ _),ext⟩
  obtain ⟨_,call,ext⟩ := TemporalCalendar.enter live shared standard x
  exact ⟨_,.regular call,ext⟩

end JsProof.Test262.TemporalNumeric
