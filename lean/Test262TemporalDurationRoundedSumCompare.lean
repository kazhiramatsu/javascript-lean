import Test262TemporalDurationRoundedSumCall

/-!
Resolve Duration.compare before evaluating its nested arithmetic call. Make two copies in argument order, read the default relativeTo option, and establish equal stored slots despite a nonzero second increment.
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
open TemporalDurationOrder (Copy Defaults copy defaults supplied args)

structure Compared (strict : Bool) (e : Env) (w : World S) (i : ObjectId) (d : Duration)
    (sub : Bool) (next : Nat) (z : World S) : Prop where
  target : Resolved strict w.heap e.r.root e.compare (.method "Duration" false "compare")
  callable : e.r.calls e.compare = true
  arguments : ∃ j t, Completed strict e w i d sub next d j t ∧
    TemporalDurationOrder.Arguments j i false (args j i false) ∧
    ∃ u v, Copy e.r t j d u ∧ Copy e.r u i d v ∧ Defaults v false z
  equal : DurationOrder.Computes d d (.number 0)
  expected : Number.ofInt (0 : Int) = Number.ofNat 0
  original : Stored e.r z i (.duration d)

theorem compareResult (strict : Bool) (h : Context e sub w)
    (slot : Stored e.r w i (.duration d)) (input : Safe sub next) (eq : Loss d sub (single next) d) :
    ∃ z, Compared strict e w i d sub next z ∧ w.extendsHeap z := by
  obtain ⟨j,t,done,wt⟩ := call strict h slot input eq
  obtain ⟨u,first,tu⟩ := copy (held done.result) eq.valid
  obtain ⟨v,second,uv⟩ := copy (held (done.unchanged.keep tu)) eq.valid
  obtain ⟨z,opts,vz⟩ := defaults v false
  have wz := World.append wt (World.append tu (World.append uv vz))
  exact ⟨z,⟨resolved _ (.method h.heap.main.first h.order),h.calls,
    ⟨j,t,done,supplied j i false,u,v,first,second,opts⟩,.identical rfl,rfl,slot.keep wz⟩,wz⟩

end JsProof.Test262.TemporalDurationRoundedSum
