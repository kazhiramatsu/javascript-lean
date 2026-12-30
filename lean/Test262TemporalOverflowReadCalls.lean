import Test262TemporalOverflowReadSequence

/-!
Connect a parsed result to the newly allocated instance, then perform the late failing conversion on the actual object literal. The data reads are in the calendar field order of the target family.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflowRead
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open TemporalInvalid (Realm Site Ready Live)
open TemporalDefault (Expect)
open TemporalLex (take Reader word string family arrow)
open TemporalTypes (TypeErrorInfo Global Fault Caught Clean Stored)
variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i d a : ObjectId}
variable {f : Family} {s : Text} {b : Bag} {p : Program} {x : Series} {v : ISO.Reading}
variable {keys : List Field} {events : List Event} {opt : Setup}
open TemporalObserved (Handles Installed install)
variable {strict : Bool} {j k : ObjectId} {q : World S}

abbrev Lookup (strict : Bool) (r : Realm) (f : Family) (w : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.fn (site f).target

structure Successful (strict : Bool) (r : Realm) (x : Series) (events : List Event)
    (v : ISO.Reading) (a d i j : ObjectId) (w t : World S) : Prop where
  resolved : Lookup strict r x.family w
  reads : Consumed x.bag x.family events w d i
  created : World.Created w r.prototype v.payload j t
  made : Ready r t x.family j
  assertion : ∀ payload, t.internal j = some payload → TemporalDefault.Matches payload x.test
  retained : Handles x.bag (labels x) t a d i
  later : w.extendsHeap t

theorem success (strict : Bool) (ctx : Context r e x.family w) (ok : Accepted x v events)
    (handles : Handles x.bag (labels x) w a d i) :
    ∃ j t, Successful strict r x events v a d i j w t := by
  obtain ⟨j,t,_,made⟩ := World.created w r.prototype ok.parsed.valid
  have keep := made
  obtain ⟨valid,_,node,slot,_,_,ex⟩ := keep
  refine ⟨j,t,ctx.global.site.resolved strict,consumed ok.reads handles,made,
    ⟨v.payload,slot,ok.parsed.brand,valid,?_⟩,?_,handles.later ex,ex⟩
  · rw [← ok.parsed.brand]
    exact node
  · intro payload hit
    cases Option.some.inj (slot.symm.trans hit)
    exact ok.result

structure Failure (strict : Bool) (r : Realm) (e : TypeErrorInfo) (x : Series)
    (events : List Event) (d i k : ObjectId) (w u t : World S) : Prop where
  resolved : Lookup strict r x.family w
  argument : TemporalTypes.Made r w x.record k u
  stored : Stored r x.record k u
  prepare : TemporalTypes.Access u k x.record (TemporalTypes.order false x.family) .proceed
  reads : Consumed x.bag x.family events u d i
  reject : Conflict x.family x.record
  thrown : Caught r e u t .range
  stable : Stored r x.record k t
  later : w.extendsHeap t

theorem failure (strict : Bool) (ctx : Context r e x.family w) (ok : Accepted x v events)
    (handles : Handles x.bag (labels x) w a d i) :
    ∃ k u t, Failure strict r e x events d i k w u t := by
  obtain ⟨k,u,made,obj,wu⟩ := TemporalTypes.made r w x.record
  have current := ctx.keep wu
  obtain ⟨t,thrown,ut⟩ := TemporalTypes.caught current.global .range
  exact ⟨k,u,t,ctx.global.site.resolved strict,made,obj,
    TemporalTypes.access obj current.clean ok.contradiction.scanned,
    consumed ok.reads (handles.later wu),ok.contradiction,thrown,obj.preserved ut,
    World.append wu ut⟩

end JsProof.Test262.TemporalOverflowRead
