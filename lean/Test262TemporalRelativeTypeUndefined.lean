import Test262TemporalRelativeTypeNoDate

/-!
Construct the options literal with an own relativeTo property whose value is undefined. The duration itself remains initialized throughout the complete option walk. The callee creates and throws a fresh RangeError.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeType
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site)
open TemporalTypes (Part Fault TypeErrorInfo)
open TemporalRelativeReject (Action Method Operands)
open TemporalRelativeShape (Installed Call)
open TemporalRelativeCalendar (Scope Other)
open TemporalWrong (Make Sample Row)
open GeneratorMeta (V key ascii)
open RelativeType (requiresDate nonzero calendar largest)
open TemporalRound (Point Held)
open Options (Measure)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {a : Action} {strict : Bool} {x : V} {d : Duration}

structure Missing (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (a : Action) (d : Duration) (i : ObjectId) (w z : World S) : Prop where
  listed : a.method.site.target.Listed
  saved : Held r w (point d) i
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn a.method.site.target
  callable : r.calls r.fn = true
  lookup : TemporalRelativeReject.ReadMethod r a.method i w
  attempt : ∃ t id, id = w.heap.nodes.length ∧
    t = w.push ((a.options .undef).object r fn) none ∧
    TemporalInvalid.Enters a.method.site t i [.object id] ∧ t.internal i = some (.duration d) ∧
    Defaulted t id a d ∧ TemporalTypes.Caught r e t z .range

theorem missing (strict : Bool) (h : Context r e fn a d i w) (ok : Needs a d) :
    ∃ z, Missing strict r e fn a d i w z ∧ w.extendsHeap z := by
  have live := h.scope.initial.home.live
  have eq : a.method.site.family = .duration := by cases a.method <;> rfl
  have lookup : TemporalRelativeReject.ReadMethod r a.method i w :=
    fun proto => TemporalInvalid.Ready.method (eq.symm ▸ h.receiver.first.ready) live proto
  let b := (a.options .undef).object r fn
  obtain ⟨_,node,_,wt⟩ := World.push_state w b none
  have t := h.keep wt
  have entered := TemporalInvalid.enters
    (s := a.method.site) (eq.symm ▸ t.receiver.first.ready) [.object w.heap.nodes.length]
  obtain ⟨z,caught,tz⟩ := TemporalTypes.caught t.scope.initial.errors .range
  exact ⟨z,⟨TemporalBuiltin.listed (Bool.and_eq_true_iff.mp ok.options).1,h.held,
    live.resolved strict,live.callable,lookup,_,_,rfl,rfl,entered,t.held.slot,
    defaulted t ok node,caught⟩,World.append wt tz⟩

end JsProof.Test262.TemporalRelativeType
