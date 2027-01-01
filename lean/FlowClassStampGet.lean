import FlowClassStampTrap

/-! The proxy dispatch proof applies to the same route table throughout
    lookup and invocation. Getter callbacks use this profile's explicit
    fallback and their target read is recorded in the observable history. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.StampFlow
open Values Objects Stamp
open Flow (Runs)
open Flow.Effect (Implements)

def requestMethod (handler : ObjectId) : Probe Choice :=
  .request (.find handler) fun
    | .choice x => .done x
    | .read _ => .blocked "unexpected read result"

def requestRead (fid handler target : ObjectId) (k : Key) (receiver : Objects.Value) : Probe Read :=
  .request (.apply fid handler target k receiver) fun
    | .read x => .done x
    | .choice _ => .blocked "unexpected lookup result"

theorem requestMethod_iff (handler : ObjectId) :
    Implements inspect (requestMethod handler) (fun h => some (trapLookup h handler .read)) := by
  intro h out u
  rw [requestMethod,Runs.request_iff]
  constructor
  · rintro ⟨_,_,_,run,last⟩
    obtain ⟨_,_,first,done⟩ := Runs.bind_iff.mp run
    cases done
    cases last
    exact (lookupBody_iff _).mp first
  · intro ok
    exact ⟨trivial,.choice out,u,Runs.bind_iff.mpr ⟨out,u,(lookupBody_iff _).mpr ok,.done⟩,.done⟩

theorem requestRead_iff (fid handler target : ObjectId) (k : Key) (receiver : Objects.Value) :
    Implements inspect (requestRead fid handler target k receiver)
      (fun h => some (trapRead h fid handler target k receiver)) := by
  intro h out u
  rw [requestRead,Runs.request_iff]
  constructor
  · rintro ⟨_,_,_,run,last⟩
    obtain ⟨_,_,first,done⟩ := Runs.bind_iff.mp run
    cases done
    cases last
    exact (trapBody_iff fid handler target k receiver).mp first
  · intro ok
    exact ⟨trivial,.read out,u,Runs.bind_iff.mpr
      ⟨out,u,(trapBody_iff fid handler target k receiver).mpr ok,.done⟩,.done⟩

theorem recorded {h t : View} {fid handler target : ObjectId}
    {name : Values.Text} {receiver : Objects.Value} {out : Read}
    (found : Objects.Get Stamp.noCalls {h with extra := h.extra ++ [name]} target (.string name)
      (.object target) h.nodes.length (out,t)) :
    Runs inspect (requestRead fid handler target (.string name) receiver) h out t :=
  (requestRead_iff _ _ _ _ _).mpr (congrArg some (Stamp.recorded found))

def get (routes : Routes) (r : ObjectId) (key : Key) : Probe Read :=
  Flow.ProxyEffect.get (hooks routes).link r requestMethod requestRead Stamp.noCalls key (.object r)

theorem get_iff (routes : Routes) (r : ObjectId) (key : Key) :
    Implements inspect (get routes r key)
      (fun h => Proxies.get (hooks routes) Stamp.noCalls h r key (.object r)) :=
  Flow.ProxyEffect.get_iff (hooks routes) r requestMethod_iff requestRead_iff _ _ _

theorem forwarding {w : World} {proxy : ObjectId} {route : Stamp.Route}
    {t : View} {key : Key} {out : Read}
    (proxyEntry : lookup proxy w.routes = some route)
    (ordinary : lookup route.target w.routes = none)
    (absent : trapLookup w.view route.handler .read = (.normal none,w.view)) :
    Runs inspect (get w.routes proxy key) w.view out t ↔
      Objects.Get Stamp.noCalls w.view route.target key (.object proxy)
        w.view.nodes.length (out,t) := by
  rw [get_iff]
  dsimp only
  rw [direct_get proxyEntry ordinary absent]
  exact Objects.get_iff.symm

end JsProof.Test262.Classes.StampFlow
