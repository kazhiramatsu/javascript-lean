import Test262TemporalRelativeZoneInvoke

/-!
Named arrays are initialized before the instance declaration. Their
initial length and present elements remain available to forEach after
the constructor call and throughout earlier callback effects.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeZone
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action Home Operands Entered ReadMethod)
open TemporalInvalid (Realm Live Caught text)
open TemporalRound (Point Held Created)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalZoneBag (Civil Convert)
open ZoneString (Zone Verdict)
open ISO.Bounds (zoneNS)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm}
  {p : Program} {m : Method} {x : Text} {strict bad : Bool} {q : Zone}

open TemporalInfinity (Sequence Series Along element)
open IntrinsicOwn (Reads)
open Assign (lengthKey)

def Execute (strict : Bool) (r : Realm) (fn : ObjectId) (m : Method)
    (w z : World S) : Body → Prop
  | .inline bs => ∃ i u, Initial strict r w m i u ∧
      Sequence (RunBlock strict r fn m i) bs u z
  | .named xs bad => ∃ a u i v,
      TemporalTypes.Literal r w (xs.map text) a u ∧ Initial strict r u m i v ∧
      Reads v.heap a lengthKey (.primitive (.number (.ofNat xs.length))) ∧
      Series (Call strict r fn m i bad) (element text a xs.length) v 0 xs z

def Executed (strict : Bool) (p : Program) (r : Realm) (fn : ObjectId) (w z : World S) :=
  Execute strict r fn p.method w z p.body ∧ w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∀ (S : Type) (r : Realm) (fn : ObjectId) (w : World S), Home r fn (action p.method) w →
    ∃ z, Executed strict p r fn w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r fn w home
  unfold Executed
  unfold check at ok
  cases e : p.body with
  | inline bs =>
    rw [e] at ok
    have items := TemporalTable.eachOfAll (Bool.and_eq_true_iff.mp ok).2
    obtain ⟨i,u,init,ready,wu⟩ := initial strict home
    have each : Along (RunBlock strict r fn p.method i) bs u := by
      intro b mem t more
      exact runBlock strict (home.keep (World.append wu more)) (ready.keep more) (items b mem)
    obtain ⟨z,proof,uz⟩ := TemporalInfinity.sequenceAt each 0
    exact ⟨_,⟨_,_,init,proof⟩,World.append wu uz⟩
  | named xs bad =>
    rw [e] at ok
    change Block.checked ⟨true,xs,bad⟩ = true at ok
    rw [Block.checked,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    have len : (xs.map text).length ≤ Arrays.maxLength := by rw [List.length_map]; exact ok.1.2
    obtain ⟨a,u,built,slots,wu⟩ := TemporalTypes.literal r w len
    rw [List.length_map] at slots
    obtain ⟨i,v,init,ready,uv⟩ := initial strict (home.keep wu)
    have wv := World.append wu uv
    have each : Along (Call strict r fn p.method i bad) xs v := by
      intro x mem t more
      exact call strict (home.keep (World.append wv more)) (ready.keep more) (TemporalTable.eachOfAll ok.2 _ mem)
    obtain ⟨z,proof,vz⟩ := TemporalInfinity.elements each (slots.later uv)
    exact ⟨z,⟨a,u,i,v,built,init,(slots.2 v uv).1,proof⟩,World.append wv vz⟩

end JsProof.Test262.TemporalRelativeZone
