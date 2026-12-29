import Test262UsingInvalidReject
import Test262ResourceThrows

/-!
Each assertion consumes the previous assertion's heap. Async callbacks allocate two fresh capabilities, reject the callback's own promise, then run the five positive helper jobs, ending in the awaiting caller. Preserve distinct identities even for identical bad operands.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingInvalid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (hooks gate load load_iff Reads)
open ResourceQueue (promise settle run)
open ResourceReject (listen complete)

def kind (async : Bool) : Resources.Kind := if async then .async else .sync

def allocate (async : Bool) (h : World) : World :=
  if async then (ResourcePromise.fresh 11 (ResourcePromise.fresh 11 h).2).2 else h

def deliver (outer : Nat) (e : ObjectId) (t : World) : Option World := do
  let s ← settle {world:=t} (outer+1) (.rejected (.object e))
  let v ← listen s outer (outer+1)
  let u ← run 5 v
  guard (complete outer u)
  return u.world

def Bound (outer : Nat) (e : ObjectId) (t h : World) : Prop :=
  ∃ s v u, settle {world:=t} (outer+1) (.rejected (.object e)) = some s ∧
    listen s outer (outer+1) = some v ∧ ResourceQueue.Drained v u ∧
    u.executed = ResourceReject.schedule outer ∧ u.finished = some ResourcePromise.success ∧
    u.jobs.queue = [] ∧ u.jobs.unhandled = [] ∧ u.jobs.fresh = outer+6 ∧ h = u.world

theorem scheduled {outer e t h} (ok : deliver outer e t = some h) : Bound outer e t h := by
  obtain ⟨s,reject,more⟩ := unpack ok
  obtain ⟨v,react,more⟩ := unpack more
  obtain ⟨u,done,more⟩ := unpack more
  obtain ⟨_,guarded,last⟩ := unpack more
  cases last
  obtain ⟨order,finished,queue,clean,fresh⟩ := gate.mp guarded
  exact ⟨s,v,u,reject,react,ResourceQueue.drained done,order,finished,
    List.isEmpty_iff.mp queue,List.isEmpty_iff.mp clean,fresh,rfl⟩

def attempt (a : Bool) (x : Input) (h : World) : Option World := do
  let k := kind a
  guard (load k h 2 "TypeError" = some (.object 20))
  let base := allocate a h
  guard (failed k x base)
  let t := (x.place base).2
  let err := ResourcePromise.makeError 12 t
  guard (load k err.2 err.1 "constructor" = some (.object 20))
  if a then deliver h.extra.store.jobs.fresh err.1 err.2 else return err.2

structure Checked (a : Bool) (x : Input) (h u : World) : Prop where
  constructorRead : Reads (kind a) h 2 "TypeError" (.object 20)
  failure : let obj := x.place (allocate a h)
            Denied (kind a) obj.2 obj.1 ∧
              Resources.select (hooks (kind a)) (kind a) obj.1 obj.2 =
                some (.typeError,obj.2)
  observed : let t := (x.place (allocate a h)).2
             let err := ResourcePromise.makeError 12 t
             t.node err.1 = none ∧ err.2.extra.errorData err.1 = true ∧
               err.2.node err.1 = some {prototype:=some 12} ∧
               Reads (kind a) err.2 err.1 "constructor" (.object 20) ∧
               Resources.next ⟨[],.error (.object err.1),false,false⟩ =
                 .done (.error (.object err.1)) ∧
               (if a then Bound h.extra.store.jobs.fresh err.1 err.2 u else u = err.2)

theorem checked {a x h u} (ok : attempt a x h = some u) : Checked a x h u := by
  obtain ⟨_,expected,rest⟩ := unpack ok
  obtain ⟨_,actual,rest⟩ := unpack rest
  obtain ⟨_,observed,last⟩ := unpack rest
  have bad := rejected (guarded actual)
  let t := (x.place (allocate a h)).2
  refine ⟨load_iff.mp (gate.mp expected),⟨bad,bad.sound⟩,
    t.allocate_fresh {prototype:=some 12},ite_eq_left rfl,
    t.node_allocate {prototype:=some 12},load_iff.mp (gate.mp observed),
    Resources.no_await _,?_⟩
  cases a
  · exact (Option.some.inj last).symm
  · exact scheduled last

end JsProof.Test262.UsingInvalid
