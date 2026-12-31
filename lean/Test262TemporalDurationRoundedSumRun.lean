import Test262TemporalDurationRoundedSumCompare

/-!
The constructed receiver survives both calls. The first rounded object flows directly into the accessor, stringifier and both argument expressions to compare.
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

structure Program where
  subtract : Bool
  distance : Nat
  next : Nat
  expected : Int
  printed : Text
  deriving Lean.ToExpr

def check (p : Program) :=
  suitable p.subtract p.distance p.next &&
    valid p.subtract p.distance p.next p.expected p.printed

structure Executed (strict : Bool) (e : Env) (w : World S) (p : Program) (z : World S) : Prop where
  math : Facts p.subtract p.distance p.next p.expected p.printed
  trace : ∃ i u k t, Constructed strict e w i u ∧ Arguments e u p.subtract p.distance p.next ∧
    Completed strict e u i (single maximum) p.subtract (delta p.subtract p.distance)
      (single p.expected) k t ∧
    Inspected strict e t k p.expected p.printed ∧
    Compared strict e t k (single p.expected) p.subtract p.next z ∧
    Stored e.r z i (.duration (single maximum))

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {e : Env} {w : World S}, Context e p.subtract w →
    ∃ t, Executed strict e w p t ∧ w.extendsHeap t

theorem verified {p} (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S e w h
  rw [check,Bool.and_eq_true] at ok
  have math := facts ok.2
  obtain ⟨i,u,ctor,wu⟩ := construct strict h
  have use := h.keep wu
  have inputs := arguments use ok.1
  obtain ⟨k,t,done,ut⟩ := call strict use ctor.result inputs.first math.first
  obtain ⟨z,last,tz⟩ := compareResult strict (use.keep ut) done.result inputs.second math.second
  exact ⟨_,⟨math,_,_,_,_,ctor,inputs,done,inspect strict use done math ut,last,
    done.unchanged.keep tz⟩,World.append wu (World.append ut tz)⟩

theorem realized {p} (ok : check p = true) (strict : Bool) :
    ∃ e, ∃ w t : World Unit, Context e p.subtract w ∧ Executed strict e w p t := by
  have h := Example.context p.subtract
  obtain ⟨_,done,_⟩ := verified ok strict h
  exact ⟨_,_,_,h,done⟩

end JsProof.Test262.TemporalDurationRoundedSum
