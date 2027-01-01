import FlowClassMethodBuild
import Test262SuperMethodReceiver

/-! Literal and class scopes differ in both strictness and property
    attributes. The getter and the method have separate identities. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperMethod.MethodFlow
open Values (Text)
open Objects (ObjectId Object)
open GeneratorMeta (V key str)
open ObjectBox (World State)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Flow.Effect (Implements)
open Objects.Compound.Property (Hooks)

def prepare (host : Host) (id : ObjectId) : Code (ObjectId × ObjectId) :=
  .read fun h => fetch (h.node id) fun o =>
  (make (ObjectBox.functionObject 0)).bind fun fn =>
  (make (ObjectBox.functionObject 0)).bind fun getter =>
    let first := o.put (key "getThis") (.data (.object fn) true host.enumerable true)
    let last := first.put (key "This") (.accessor (some getter) none host.enumerable true)
    .read fun t => .write (t.setNode id last) (.done (fn,getter))

theorem prepare_effect (host id h) :
    effect (prepare host id) h = (callbacks host h id).map (fun r => ((r.1,r.2.1),r.2.2)) := by
  unfold prepare callbacks
  rw [effect]
  cases h.node id <;> rfl

def classReceiver : Code CallSite :=
  (layout none).bind fun a =>
  (prepare .cls a.prototype).bind fun pair =>
  (layout (some a)).bind fun b =>
  (installMethod .cls b.prototype).bind fun fn =>
  (entry true b.prototype b.prototype fn).bind fun scope =>
    .read fun t => .done ⟨scope,pair.1,some pair.2,t⟩

def objectReceiver (strict : Bool) : Code CallSite :=
  (make (ordinary [])).bind fun a =>
  (prepare .literal a).bind fun pair =>
  (make (ordinary [])).bind fun b =>
  (installMethod .literal b).bind fun fn =>
  (connect b a).bind fun _ =>
  (entry strict b b fn).bind fun scope =>
    .read fun t => .done ⟨scope,pair.1,some pair.2,t⟩

def receive (strict : Bool) : Host → Code CallSite
  | .cls => classReceiver
  | .literal => objectReceiver strict

theorem receive_effect (strict host) :
    effect (receive strict host) Delete.initial =
      (receiverSite strict host).map (fun site => (site,site.heap)) := by
  cases host <;> rfl

end JsProof.Test262.SuperMethod.MethodFlow
