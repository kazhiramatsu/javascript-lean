import Test262TemporalOffsetTypesEnter
import Test262TemporalOffsetTypesLabel

/-!
Each iteration makes one record. For comparison the same object is
used again after the first exception. The order comes from the two
argument lists even when the diagnostic labels are identical.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOffsetTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Caught Fault Part)
open TemporalCalendar (Sample Make)
open TemporalRound (Held Created Point)
open GeneratorMeta (V key ascii)
open TemporalZoneTypes (Plain Encoded encoded)
variable {S : Type} {w t u z : World S} {r : Realm} {te : TypeErrorInfo}
  {b : Entry} {p : Program} {strict : Bool} {v : V} {x : Text} {opt : Option Text}
  {i j k : ObjectId} {m : Method} {a : TemporalZoneBag.Kind} {fn : ObjectId}

structure Attempt (strict : Bool) (r : Realm) (te : TypeErrorInfo) (fn : ObjectId)
    (b : Entry) (i j k : ObjectId) (opt : Option Text) (later : Bool) (v : V)
    (w z : World S) : Prop where
  label : Label w r b.nested v
  listed : b.site.target.Listed
  callee : TemporalBuiltin.Resolved strict w.heap r.root r.fn b.site.target
  callable : r.calls r.fn = true
  method : GetMethod r b w i
  mode : Allowed b opt
  run : ∃ u, Enter r fn b i j k opt later w u ∧ Failure u r k b.nested v ∧
    Caught r te u z (expected b.nested v)
  held : Bound r b i j z

theorem attempt (strict later : Bool) (h : Home r te fn b w) (pair : Bound r b i j w)
    (obj : Plain r bag .offset v w k) (mode : Allowed b opt) (bad : Rejected w r b.nested v)
    (shown : Labelable v) :
    ∃ z, Attempt strict r te fn b i j k opt later v w z ∧ w.extendsHeap z := by
  obtain ⟨u,entry,wu⟩ := enter (later := later) h pair k mode
  have now := h.keep wu
  have failing := failure now (obj.keep wu) (bad.more wu)
  obtain ⟨z,err,uz⟩ := TemporalTypes.caught now.global (expected b.nested v)
  have ext := World.append wu uz
  exact ⟨_,⟨label h bad shown,listed _,h.global.site.resolved strict,h.global.site.callable,
    found h pair,mode,⟨u,entry,failing,err⟩,pair.more ext⟩,ext⟩

def Body (strict : Bool) (r : Realm) (te : TypeErrorInfo) (fn : ObjectId)
    (b : Entry) (i j : ObjectId) (opt : Option Text) (v : V) (w z : World S) :=
  ∃ k u t, Encoded r w bag .offset v k u ∧ Attempt strict r te fn b i j k opt false v u t ∧
    if b = .zoned .compare then Attempt strict r te fn b i j k opt true v t z else t = z

theorem body (strict : Bool) (h : Home r te fn b w) (pair : Bound r b i j w)
    (mode : Allowed b opt) (bad : Rejected w r b.nested v) (shown : Labelable v) :
    ∃ z, Body strict r te fn b i j opt v w z ∧ w.extendsHeap z := by
  obtain ⟨k,u,built,node,wu⟩ := encoded r w bag .offset v
  obtain ⟨t,first,ut⟩ := attempt strict false (h.keep wu) (pair.more wu)
    node mode (bad.more wu) shown
  have wt := World.append wu ut
  by_cases eq : b = .zoned .compare
  · obtain ⟨z,second,tz⟩ := attempt strict true (h.keep wt) (pair.more wt)
      (node.keep ut) mode (bad.more wt) shown
    exact ⟨z,⟨k,u,t,built,first,by rw [ite_eq_left eq]; exact second⟩,World.append wt tz⟩
  exact ⟨t,⟨k,u,t,built,first,by rw [ite_eq_right eq]⟩,wt⟩

end JsProof.Test262.TemporalOffsetTypes
