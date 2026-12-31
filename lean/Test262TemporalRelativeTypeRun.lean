import Test262TemporalRelativeTypeRead

/-!
The two arrays are built at different times. Follow both loops through the final assertion with the same initialized duration. In particular the second table sees the heap and next symbol counter left by the first.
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

open TemporalRelativeCalendar (ForEach)
variable {p : Program}

def Executed (strict : Bool) (p : Program) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (w z : World S) :=
  ∃ d i t u, TemporalRound.Converted p.input (point d) ∧
    TemporalRelativeReject.Constructed strict r w p.input i t ∧
    Held r t (point d) i ∧
    ForEach r p.before (Line strict r e fn p.action d i) t u ∧
    ForEach r p.after (Wrong strict r e fn p.action i) u z ∧
    Held r z (point d) i ∧ w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∀ (S : Type) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (w : World S),
    Scope r e fn p.action w → ∃ z, Executed strict p r e fn w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r e fn w h
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨control,prim⟩,obj⟩ := ok
  cases arg : duration p.input with
  | none => rw [arg] at control;cases control
  | some d =>
    rw [arg] at control
    have boundary : Needs p.action d := needs control
    obtain ⟨i,t,made,ready,wt⟩ := construct strict h arg
    obtain ⟨u,left,tu⟩ := first strict ready boundary prim
    obtain ⟨z,right,uz⟩ := wrong strict (ready.keep tu) boundary obj
    have tz := World.append tu uz
    exact ⟨_,d,i,t,u,TemporalRound.converted (prepared arg),made,ready.held,left,right,
      ready.held.more tz,World.append wt tz⟩

end JsProof.Test262.TemporalRelativeType
