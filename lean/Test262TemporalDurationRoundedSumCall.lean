import Test262TemporalDurationRoundedSumInput

/-!
The method is looked up before the argument object is allocated. The brand check sees that object. Read the returned microseconds getter and dispatch toString on the very same receiver.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationRoundedSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DurationRoundedSum
open Objects.Temporal.SubsecondShift (maximum)
open Rounding (orient)
open Resolution (field Captured save Saved)
open TemporalDurationExcess (action signs adjust Sign)
open TemporalInvalid (Realm Live MemberLookup Enters)
open TemporalDurationString (Stored Make make_duration)
open TemporalTypes (Bag Part Clean durationKeys duration)
open TemporalBuiltin (ValueSlot Resolved resolved)
open GeneratorMeta (V key ascii)
open TemporalRound (Held)
open TemporalRelativeType (point)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId}
  {sub strict : Bool} {a b c d : Duration} {r : Realm} {e : Env} {n out : Int} {diff next : Nat} {txt : Text}

structure Completed (strict : Bool) (e : Env) (w : World S) (i : ObjectId)
    (a : Duration) (sub : Bool) (n : Int) (d : Duration) (k : ObjectId) (t : World S) : Prop where
  known : (action sub).target.Listed
  resolved : Resolved strict w.heap e.r.root e.r.fn (action sub).target
  callable : e.r.calls e.r.fn = true
  slot : Stored e.r w i (.duration a)
  lookup : MemberLookup e.r (action sub) w i
  input : Safe sub n
  calculation : Loss a sub (single n) d
  order : ∃ j u v, TemporalTypes.Made e.r w (bag n) j u ∧
    Enters (action sub) u i [.object j] ∧ TemporalTypes.ToDuration e.r u (bag n) j sub v ∧
    Make e.r v (.duration d) k t
  result : Stored e.r t k (.duration d)
  separate : k ≠ i
  unchanged : Stored e.r t i (.duration a)

theorem call (strict : Bool) (h : Context e sub w)
    (slot : Stored e.r w i (.duration a)) (input : Safe sub n) (loss : Loss a sub (single n) d) :
    ∃ k t, Completed strict e w i a sub n d k t ∧ w.extendsHeap t := by
  obtain ⟨j,u,made,obj,wu⟩ := TemporalTypes.made e.r w (bag n)
  obtain ⟨v,read,uv⟩ := TemporalTypes.toDuration obj (h.keep wu).heap.clean input.reads
  obtain ⟨k,t,result,stored,vt⟩ := make_duration e.r v loss.valid
  have wv := World.append wu uv
  have wt := World.append wv vt
  have ready : TemporalInvalid.Ready e.r w (action sub).family i := slot.ready
  refine ⟨k,t,⟨?_,h.heap.main.resolved strict,h.heap.main.callable,slot,
    ready.method h.heap.main (by cases sub <;> rfl),input,loss,⟨j,u,v,made,
      TemporalInvalid.enters (ready.preserved wu) _,read,result⟩,stored,
    TemporalDurationExactSum.fresh (slot.keep wv) result,slot.keep wt⟩,wt⟩
  apply TemporalBuiltin.listed
  cases sub <;> decide

theorem held (slot : Stored r w i (.duration d)) : Held r w (point d) i :=
  ⟨slot.ready,slot.slot⟩

structure Inspected (strict : Bool) (e : Env) (w : World S) (k : ObjectId)
    (out : Int) (txt : Text) : Prop where
  number : (Literal.integer out).Exact
  getter : TemporalAccessor.Obtained e.access site w k (.integer out)
  formatted : TemporalBinaryDuration.Print strict e.r w k (single out) txt

theorem inspect (strict : Bool) (h : Context e sub w)
    (done : Completed strict e w i a sub n (single out) k t)
    (ok : Facts sub diff next out txt) (ext : w.extendsHeap t) :
    Inspected strict e t k out txt := by
  obtain ⟨_,_,_,_,_,_,made⟩ := done.order
  have live := h.keep ext
  exact ⟨SubsecondShift.signedUnits ok.precise,
    TemporalAccessor.obtained live.access made.created rfl rfl,
    TemporalBinaryDuration.printResult strict live.printer (held done.result) ok.printed⟩

end JsProof.Test262.TemporalDurationRoundedSum
