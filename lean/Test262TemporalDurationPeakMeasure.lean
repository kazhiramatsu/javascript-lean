import Test262TemporalDurationPeakPatch
import Test262TemporalHalfPointTotal

/-!
The string unit shorthand constructs a null-prototype options object with one data property. Read relativeTo and unit in order, validate the plural seconds spelling, then use the exact normalized ratio.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationPeak
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Resolution (save Saved)
open DurationTime (fixed sum Sum)
open Rounding (orient)
open TemporalDurationReject (Fields Pristine Prepared)
open TemporalDurationLimit (Source Row Pair Pairs Loaded Unpack Destructure label)
open TemporalDurationString (Stored Make make_duration)
open TemporalDurationTables (operand Converted converted)
open TemporalInvalid (Realm Live MemberLookup Enters Site)
open TemporalBuiltin (ValueSlot Resolved)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k l fn : ObjectId} {r : Realm}
  {neg sub strict : Bool} {d a b c : Duration} {row : Row} {ys : List Row} {x y : V} {m : Mode} {e : Env} {edit : Bool}

def request : V := .primitive (.text (ascii "seconds"))
def options := Object.put {} (key "unit") (.data request true true true)

structure SecondsOption (w : World S) (t : World S) : Prop where
  object : ∃ j, w.heap.node j = none ∧ t = w.push options none ∧
    t.heap.node j = some options ∧ t.internal j = none ∧
    (∀ fn : Calls S, Get fn t.heap j (key "relativeTo") (.object j) 1 (.normal .undef,t.heap)) ∧
    IntrinsicOwn.Reads t.heap j (key "unit") request
  unit : Options.unitName (ascii "seconds") = some .second
  plan : TemporalHalfPoint.settings .second = true

theorem secondsOption (w : World S) : ∃ t, SecondsOption w t ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,blank,ext⟩ := World.push_state w options none
  refine ⟨_,⟨⟨_,fresh,rfl,node,blank,?_,?_⟩,rfl,rfl⟩,ext⟩
  · intro fn
    exact ⟨_,Search.missing node rfl rfl,Objects.Read.absent⟩
  · exact IntrinsicOwn.HasSlot.read (show IntrinsicOwn.HasSlot _ _ _
      (.data request true true true) from ⟨options,node,rfl⟩)

structure Observed (strict : Bool) (e : Env) (w : World S) (i : ObjectId) (d : Duration)
    (edit neg : Bool) (z : World S) : Prop where
  declared : Bound strict "result" (.object i)
  peak : Peak neg d
  trace : ∃ k t, Change strict e w i d edit k t ∧
    Stored e.base t k (.duration (if edit then patch d else d)) ∧
    Resolved strict t.heap e.base.root e.totalFn totalSite.target ∧
    MemberLookup e.totals totalSite t k ∧ Enters totalSite t k [request] ∧ SecondsOption t z
  answer : Total (if edit then patch d else d) neg
  kept : Stored e.base z i (.duration d)

theorem observe (strict : Bool) (home : Context e m w) (slot : Stored e.base w i (.duration d))
    (h : Measured neg edit d) : ∃ z, Observed strict e w i d edit neg z ∧ w.extendsHeap z := by
  obtain ⟨_,t,swap,current,wt⟩ := change strict home slot (edit := edit) h.2.peak.stored.output
  obtain ⟨_,opts,tz⟩ := secondsOption t
  have active := (home.keep wt).total
  have ready : TemporalInvalid.Ready e.totals t totalSite.family _ := current.ready
  have wz := World.append wt tz
  exact ⟨_,⟨bound _ _ _,h.1,⟨_,_,swap,current,active.resolved strict,ready.method active rfl,
    TemporalInvalid.enters ready _,opts⟩,h.2,slot.keep wz⟩,wz⟩

end JsProof.Test262.TemporalDurationPeak
