import FlowTemporalDurationStringTransfer

/-!
Materialize both arguments one at a time in source order. Comparing against a
duration already parsed by the observer is justified only if both conversions
return that duration and the two fresh records remain available.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationStringComposition
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (key V)
open TemporalInvalid (Realm Site)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open TemporalShiftSeriesComposition (make make_iff stored stored_iff verify verify_iff Frame
  combine stationary allocation_frame)
variable {S : Type} {sys : Machine S} {r : Realm} {s : Site} {w t u z h : World S}
  {f : Family} {i j a b : ObjectId} {x y : Payload} {d : Duration} {value : V}
  {strict helper sub first : Bool} {text : Text} {n : Int} {name : String}
open TemporalDurationString (Argument Call Query Statement Make Stored Ambient Expect Observed
  Converted Invocation Epoch Left Compared Env fresh reserve Answer Runs Locals)
variable {expected : Expect} {result : TemporalDurationString.Result} {e : Env}
  {p : TemporalDurationString.Program} {q : Query} {arg : Argument} {op : Call}
open TemporalShiftSeries (Locations put)
variable {loc : Locations} {flag : Bool} {items rest : List Statement}

open TemporalDurationGraphComposition (convert convert_iff)
variable {other : V}

def toDuration (r : Realm) (value : V) (d : Duration) : Code S ObjectId :=
  (convert r value).bind fun made =>
    seq (ensure (decide (made.1 = d))) (.done made.2)

theorem to_duration :
    Flow.Runs sys (toDuration r value d) w i t ↔ Converted r value d w i t := by
  rw [toDuration,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨got,j⟩,_,conversion,tail⟩
    rw [test_step,decide_eq_true_eq] at tail
    obtain ⟨rfl,h⟩ := tail
    cases h
    exact convert_iff.mp conversion
  · intro h
    exact ⟨(d,i),t,convert_iff.mpr h,test_step.mpr ⟨decide_eq_true rfl,.done⟩⟩

def comparison (r : Realm) (first : Bool) (value other : V) (d : Duration) : Code S Unit :=
  (toDuration r (Left first value other) d).bind fun a =>
    (toDuration r (Left first other value) d).bind fun b =>
      seq (stored r a (.duration d)) <|
        seq (stored r b (.duration d)) <|
          ensure (decide (a ≠ b))

theorem comparison_iff :
    Flow.Runs sys (comparison r first value other d) w () t ↔ Compared r first value other d w t := by
  rw [comparison,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨a,u,one,rest⟩
    obtain ⟨b,_,two,tail⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨_,hit,rest⟩ := seq_iff.mp tail
    obtain ⟨left,rfl⟩ := stored_iff.mp hit
    obtain ⟨_,hit,last⟩ := seq_iff.mp rest
    obtain ⟨right,rfl⟩ := stored_iff.mp hit
    obtain ⟨sep,rfl⟩ := ensure_iff.mp last
    exact ⟨a,b,u,to_duration.mp one,to_duration.mp two,left,right,of_decide_eq_true sep⟩
  · rintro ⟨a,b,u,one,two,left,right,sep⟩
    exact ⟨a,u,to_duration.mpr one,Flow.Runs.bind_iff.mpr ⟨b,t,to_duration.mpr two,
      seq_iff.mpr ⟨t,stored_iff.mpr ⟨left,rfl⟩,seq_iff.mpr ⟨t,stored_iff.mpr ⟨right,rfl⟩,
        ensure_iff.mpr ⟨decide_eq_true sep,rfl⟩⟩⟩⟩⟩

end JsProof.Test262.TemporalDurationStringComposition
