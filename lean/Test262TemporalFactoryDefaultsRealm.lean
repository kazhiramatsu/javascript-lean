import Test262TemporalFactoryDefaultsSettings

/-!
One growing heap carries the constructor, factory, actual accessor descriptors, option prototypes and the array. An explicit installation witnesses the hypotheses in every family.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFactoryDefaults
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live)
open TemporalTypes (Bag Part Atom Clean)
open TemporalDefault (Expect)
open TemporalOverflow (Item Held Backed factoryOK)
open TemporalInlineOptions (Parents)
open Constrain (Form)
open TemporalHelpers (Helper)
variable {S : Type} {w t u z : World S} {f : Family} {i j k func : ObjectId} {v : Payload}
variable {r : Realm} {strict : Bool} {x : Item} {y : V} {b : Bag}

structure Setup where
  temporal : TemporalReplica.Realm
  base : ObjectId
  functionProto : ObjectId
  arrayProto : ObjectId

-- RangeError is unreachable on these returns. Only the shared successful
-- constructor, object, array and factory slots of this view are consulted.
def Setup.runtime (q : Setup) : Realm :=
  ⟨⟨q.temporal.root,q.base,q.arrayProto,q.temporal.ctor,q.temporal.proto,
    q.temporal.factory,q.temporal.calls⟩,q.base,q.base⟩

structure Ready (q : Setup) (f : Family) (w : World S) : Prop where
  api : TemporalReplica.Live q.temporal f w
  clean : Clean q.runtime w
  parents : Parents q.runtime q.functionProto w
  array : ∃ o, w.heap.node q.arrayProto = some o ∧ o.prototype = some q.base

variable {q : Setup}

theorem Ready.keep (h : Ready q f w) (e : w.extendsHeap t) : Ready q f t := by
  obtain ⟨o,node,base⟩ := h.array
  exact ⟨h.api.later e,h.clean.preserved e,h.parents.keep e,⟨o,(e.2 _ _ node).1,base⟩⟩

theorem possible (f : Family) : ∃ q, ∃ w : World Unit, Ready q f w := by
  let a := TemporalReplica.world f
  let b := a.push {} none
  let child : Object := {prototype := some a.heap.nodes.length}
  let c := b.push child none
  obtain ⟨_,root,_,ab⟩ := World.push_state a {} none
  obtain ⟨_,func,_,bc⟩ := World.push_state b child none
  obtain ⟨_,array,_,cd⟩ := World.push_state c child none
  have base := ((World.append bc cd).2 _ _ root).1
  refine ⟨⟨TemporalReplica.realm f,a.heap.nodes.length,b.heap.nodes.length,c.heap.nodes.length⟩,
    c.push child none,(TemporalReplica.ready f).later (World.append ab (World.append bc cd)),
    ⟨_,base,rfl,fun _ => rfl⟩,⟨⟨_,base,rfl,fun _ => rfl⟩,
    ⟨child,(cd.2 _ _ func).1,rfl,fun _ => rfl⟩⟩,⟨_,array,rfl⟩⟩

end JsProof.Test262.TemporalFactoryDefaults
