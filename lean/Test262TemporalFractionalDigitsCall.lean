import Test262TemporalFractionalDigitsTrace

/-!
Resolve the method on the receiver before evaluating the call's
argument. Check the brand for the actual argument list. A fresh
null-prototype options object represents an absent argument. A
failed conversion allocates the realm's RangeError on the same heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFractionalDigits
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Options (Field Step Decision)
open Objects.Temporal.FractionalDigits (Layout Floor numeric Fixed matchesFixed)
open TemporalInvalid (Realm Site Live Caught)
open TemporalPrecision (Entries Bag Pristine Seen)
open TemporalStringPrecision (Saved site)
open TemporalLex (Reader take word string endTest)

variable {S : Type} {w u t : World S} {r : Realm} {fn i j : ObjectId}
  {v : Payload} {q : Query} {l : Option Layout}

inductive Completed (r : Realm) (w : World S) : Option Text → World S → Prop where
  | returns {s} : Completed r w (some s) w
  | throws {t : World S} : Caught r w t → Completed r w none t

structure Observed (r : Realm) (fn : ObjectId) (w : World S) (v : Payload) (i : ObjectId)
    (q : Query) (j : ObjectId) (u t : World S) : Prop where
  target : TemporalInvalid.MemberLookup r (site v.family) w i
  callable : r.calls r.fn = true
  argument : u = w.push (q.bag.object r fn) none
  fresh : w.heap.node j = none
  allocated : j = w.heap.nodes.length
  enters : TemporalInvalid.Enters (site v.family) u i (q.args j)
  reads : ∃ p, Measured u j q.bag v.family p ∧ Judged v q.expected p
  completion : Completed r u q.expected t
  receiver : Saved r t v i

theorem finish (live : Live r (site v.family) w) {s} (done : Judged v s l) :
    ∃ t, Completed r w s t ∧ w.extendsHeap t := by
  cases done with
  | same h => exact ⟨_,.returns,World.unchanged _⟩
  | invalid =>
    obtain ⟨t,h,preserve⟩ := TemporalInvalid.caught live
    exact ⟨_,.throws h,preserve⟩

theorem invoke (live : Live r (site v.family) w) (clean : Pristine r fn w)
    (saved : Saved r w v i) (ok : q.test v = true) :
    ∃ j u t, Observed r fn w v i q j u t ∧ w.extendsHeap t := by
  unfold Query.test at ok
  cases eq : measured v.family q.bag with
  | none => rw [eq] at ok; cases ok
  | some p =>
    rw [eq] at ok
    have eval : Judged v q.expected p := judged ok
    obtain ⟨fresh,node,_,ext⟩ := World.push_state w (q.bag.object r fn) none
    have read := measured_ok (TemporalPrecision.visible (clean.more ext) (b := q.bag) node) eq
    obtain ⟨t,done,more⟩ := finish (live.preserved ext) eval
    have keep := World.append ext more
    refine ⟨_,_,_,⟨saved.ready.method live rfl,live.callable,rfl,fresh,rfl,?_,⟨p,read,eval⟩,
      done,saved.keep keep⟩,keep⟩
    exact TemporalInvalid.enters (saved.keep ext).ready _

end JsProof.Test262.TemporalFractionalDigits
