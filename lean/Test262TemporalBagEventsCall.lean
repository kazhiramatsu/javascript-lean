import Test262TemporalBagEventsCheck
import Test262TemporalStringPrecisionCall

/-!
The receiver and intrinsic lookup survive allocations on the first call.
A retry starts with an empty log, replays all duration accesses on that
same receiver, then GetOptionsObject rejects null before any option
property can be read. Check the error constructor in the original realm.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBagEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready)
open TemporalTypes (TypeErrorInfo Global)
open TemporalOptions.Read (strings)
open TemporalTypes (Part durationKeys negateDuration)
open TemporalInvalid (New MemberLookup Enters)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Caught caught CreatedDuration createDuration)

variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i : ObjectId}
  {p : Program} {b : Bag} {sub : Bool} {d : Duration} {xs : Events} {v y : Payload}

def Materialized (r : Realm) (w : World S) (b : Bag) (sub : Bool)
    (d : Duration) (xs : Events) (t : World S) :=
  DurationInput b sub d xs ∧ ∃ j m, CreatedDuration r w d j m ∧
    if sub then ∃ k, CreatedDuration r m (negateDuration d) k t else t = m

theorem materialize (r : Realm) (w : World S) (h : DurationInput b sub d xs) :
    ∃ t, Materialized r w b sub d xs t ∧ w.extendsHeap t := by
  obtain ⟨j,m,first,grow⟩ := createDuration r w h.valid
  cases sub with
  | false => exact ⟨_,⟨h,j,m,first,rfl⟩,grow⟩
  | true =>
    obtain ⟨k,t,second,more⟩ := createDuration r m (h.inverted rfl)
    exact ⟨_,⟨h,j,m,first,k,second⟩,World.append grow more⟩

def Receiver (r : Realm) (p : Program) (v : Payload) (i : ObjectId) (w : World S) :=
  Ready r w p.site.family i ∧ w.internal i = some v

theorem Receiver.later (h : Receiver r p v i w) (g : w.extendsHeap t) :
    Receiver r p v i t := by
  obtain ⟨_,_,_,_,node⟩ := h.1
  exact ⟨h.1.preserved g,(g.2 _ _ node).2.trans h.2⟩

def Started (r : Realm) (p : Program) (v : Payload) (i : ObjectId) (w u : World S) :=
  MemberLookup r p.site w i ∧ (∀ args, Enters p.site w i args) ∧
    w.internal i = some v ∧ Materialized r w p.fields p.sub (operand p.fields) p.expected u

theorem beginCall (recv : Receiver r p v i w) (ready : Global r e p.site w)
    (h : Evaluation p v y) :
    ∃ u, Started r p v i w u ∧ w.extendsHeap u := by
  obtain ⟨u,s,grow⟩ := materialize r w h.converted
  have method : p.site.op.proto = true := by
    unfold Program.site
    cases p.sub <;> rfl
  exact ⟨_,⟨recv.1.method ready.site method,TemporalInvalid.enters recv.1,recv.2,s⟩,grow⟩

def FirstReturn (r : Realm) (p : Program) (v y : Payload) (u : World S)
    (j : ObjectId) (t : World S) :=
  Checked y p.expected p.kind ∧ DurationTime.Shift p.sub (applied v (operand p.fields)) v y ∧
    u.create r.prototype y = some (j,t) ∧ u.Created r.prototype y j t

theorem returned (r : Realm) (w : World S) (h : Evaluation p v y) :
    ∃ j t, FirstReturn r p v y w j t ∧ w.extendsHeap t := by
  obtain ⟨j,t,make,state⟩ := World.created w r.prototype (v := y) h.arithmetic.valid
  exact ⟨j,t,⟨h.checked,h.arithmetic,make,state⟩,state.2.2.2.2.2.2⟩

def RejectedNull (w : World S) :=
  ∀ (A : Type) (next : Options.Argument → Heap S → Option (Outcome S A)),
    Options.resolve .optional (.primitive .null) w.heap next = some (.typeError,w.heap)

def Retry (r : Realm) (e : TypeErrorInfo) (p : Program) (v : Payload)
    (i : ObjectId) (w t : World S) :=
  ∃ u, Started r p v i w u ∧ RejectedNull u ∧ Caught r e u t .type

theorem retry (recv : Receiver r p v i w) (ready : Global r e p.site w)
    (h : Evaluation p v y) :
    ∃ t, Retry r e p v i w t ∧ w.extendsHeap t := by
  obtain ⟨u,start,grow⟩ := beginCall recv ready h
  obtain ⟨t,fault,more⟩ := caught (ready.preserved grow) .type
  exact ⟨t,⟨u,start,(Options.type_gate _).mp rfl,fault⟩,World.append grow more⟩

end JsProof.Test262.TemporalBagEvents
