import FlowClassProxyLinkCheck

/-! Model trap lookup, forwarding, throwing getters, callback invocation
    and invariant checks at every layer. Increasing the recursion
    budget cannot replace a completed trace with another result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ProxyPrototype.LinkFlow
open Objects
open GeneratorMeta (V Store key str flag num)
open ProxyCall (Env bind change dataObject arrayObject)
open Flow.Linear (sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

def choose (i : ObjectId) (q : Query) : Code Path :=
  .read fun s =>
  match s.link i with
  | none => .done .ordinary
  | some link => fetch (find link.handler s.handlers) fun h =>
    match findTrap h q.method with
    | .missing | .absent _ => .done (.forward link.target)
    | .getterThrows => .done (.getter link.handler)
    | .method cb => .done (.invoke link cb)

theorem chosen (i q s) : Reads s (choose i q) (select s i q) := by
  rw [Reads,choose,Flow.Linear.effect,select]
  cases s.link i with
  | none => rfl
  | some link =>
    apply Reads.fetch
    intro h
    cases findTrap h q.method <;> rfl

def layer (route : Route) : Route := fun i q =>
  (choose i q).bind fun
  | .ordinary => direct i q
  | .forward target => route target q
  | .getter h => .done (.abrupt (.getter q.method),[.getter i h q.method])
  | .invoke link cb =>
    next (callback i link q cb) (validate route link.target q)

theorem layered {route vm} (ok : Models route vm) :
    Models (layer route) (ProxyPrototype.layer vm) := by
  intro i q s
  rw [layer,ProxyPrototype.layer]
  apply Same.from_query (chosen i q s)
  intro path
  cases path with
  | ordinary => exact direct_effect ..
  | forward target => exact ok target q s
  | getter => rfl
  | invoke link cb =>
    exact (called_effect i link q cb s).then_do (validated ok link.target q)

def drive : Nat → Route
  | 0 => fun _ _ => .blocked "nested proxy budget exhausted"
  | n+1 => layer (drive n)

theorem driven (fuel) : Models (drive fuel) (ProxyPrototype.drive fuel) := by
  induction fuel with
  | zero => exact fun _ _ _ => rfl
  | succ _ ih => exact layered ih

def method (i : ObjectId) (q : Query) : Work :=
  .read fun s => drive (s.links.length + 1) i q

theorem method_effect (i q s) : Same (method i q) s (runMethod s i q) :=
  driven (s.links.length+1) i q s

def Finished (p : Work) (s : World) (r : Response) (es : Log) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start p s) (Flow.VM.start (.done (r,es)) t)

theorem method_iff {i q s r es t} :
    Finished (method i q) s r es t ↔ Executed s i q (r,es,t) :=
  (method_effect i q s).trace.trans runMethod_iff

theorem fuel_increase {i q s n r es t} (ran : Finished (drive n i q) s r es t) (k : Nat) :
    Finished (drive (n+k) i q) s r es t :=
  (driven (n+k) i q s).trace.mpr (drive_more ((driven n i q s).trace.mp ran) k)

end JsProof.Test262.ProxyPrototype.LinkFlow
