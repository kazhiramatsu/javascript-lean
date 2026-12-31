import Test262TemporalStringSumCheck

/-!
The method is dispatched twice on the same initialized receiver. Keep the first return object live through the second call and its caught conversion error.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Resolution (save Saved)
open DurationTime (sum Sum)
open TemporalDurationExcess (action signs adjust Env Context)
open TemporalInvalid (Realm MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalCalendarSum (Converted stringInput)
open TemporalDurationExactSum (Record fields actual usable From create fresh)
open TemporalTypes (Part)
open TemporalBuiltin (Resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId} {e : Env}
  {sub strict : Bool} {a b c d : Duration} {r : Realm} {s bad : Text} {xs : List Literal}

structure Entered (strict : Bool) (e : Env) (w : World S) (i : ObjectId) (a : Duration)
    (sub : Bool) (s : Text) : Prop where
  listed : (action sub).target.Listed
  method : Resolved strict w.heap e.base.root e.base.fn (action sub).target
  callable : e.base.calls e.base.fn = true
  receiver : Stored e.base w i (.duration a)
  lookup : MemberLookup e.base (action sub) w i
  entry : Enters (action sub) w i [.primitive (.text s)]

theorem entered (strict : Bool) (s : Text) (h : Context e sub w)
    (slot : Stored e.base w i (.duration a)) : Entered strict e w i a sub s := by
  have ready : TemporalInvalid.Ready e.base w (action sub).family i := slot.ready
  refine ⟨?_,h.main.resolved strict,h.main.callable,slot,ready.method h.main (by cases sub <;> rfl),
    TemporalInvalid.enters ready _⟩
  apply TemporalBuiltin.listed
  cases sub <;> decide

structure Sequence (strict : Bool) (e : Env) (w : World S) (i : ObjectId) (a : Duration)
    (sub : Bool) (s bad : Text) (xs : List Literal) (z : World S) : Prop where
  first : Entered strict e w i a sub s
  trace : ∃ b d k u t,
    Converted e.base w sub (.iso s) (.primitive (.text s)) b u ∧
    Result a sub s xs b d ∧ Make e.base u (.duration d) k t ∧ k ≠ i ∧
    Stored e.base t k (.duration d) ∧ xs = d.fields.map Literal.integer ∧
    Entered strict e t i a sub bad ∧ BadPrefix bad ∧ Caught e.base t z ∧
    Stored e.base z k (.duration d)
  retained : Stored e.base z i (.duration a)

theorem sequence (strict : Bool) (h : Context e sub w) (slot : Stored e.base w i (.duration a))
    (yes : accepted a sub s xs = true) (no : missing bad = true) :
    ∃ z, Sequence strict e w i a sub s bad xs z ∧ w.extendsHeap z := by
  obtain ⟨b,d,result⟩ := checked yes
  obtain ⟨u,arg,wu⟩ := stringInput w e.base result.parse result.valid result.signed
  obtain ⟨k,t,made,output,ut⟩ := make_duration e.base u result.captured.output
  have wt := World.append wu ut
  have next := h.keep wt
  obtain ⟨z,caught,tz⟩ := TemporalInvalid.caught next.main
  have wz := World.append wt tz
  exact ⟨_,⟨entered strict s h slot,⟨_,_,_,_,_,arg,result,made,fresh (slot.keep wu) made,output,
    TemporalHelpers.duration_result result.helper,entered strict bad next (slot.keep wt),
    badPrefix no,caught,output.keep tz⟩,slot.keep wz⟩,wz⟩

end JsProof.Test262.TemporalStringSum
