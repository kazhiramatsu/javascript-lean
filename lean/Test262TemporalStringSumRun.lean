import Test262TemporalStringSumCall

/-!
Start at the static factory call and continue through the final throw in the same heap. Exhibit an initial realm for each mode.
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

structure Program where
  input : Record
  subtract : Bool
  arg : Text
  expected : List Literal
  bad : Text
  deriving Lean.ToExpr

def check (p : Program) :=
  usable p.input && accepted (actual p.input) p.subtract p.arg p.expected && missing p.bad

def Executed (strict : Bool) (e : Env) (w : World S) (p : Program) (z : World S) :=
  ∃ i t, From strict e w p.input i t ∧
    Sequence strict e t i (actual p.input) p.subtract p.arg p.bad p.expected z

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {e : Env} {w : World S}, Context e p.subtract w →
    ∃ z, Executed strict e w p z ∧ w.extendsHeap z

theorem verified {p} (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S e w h
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨i,t,made,wt⟩ := create strict h ok.1.1
  obtain ⟨z,seq,tz⟩ := sequence strict (h.keep wt) made.output ok.1.2 ok.2
  exact ⟨_,⟨_,_,made,seq⟩,World.append wt tz⟩

theorem realized {p} (ok : check p = true) (strict : Bool) :
    ∃ e, ∃ w t : World Unit, Context e p.subtract w ∧ Executed strict e w p t := by
  have h := TemporalDurationExcess.Example.context p.subtract
  obtain ⟨_,done,_⟩ := verified ok strict h
  exact ⟨_,_,_,h,done⟩

end JsProof.Test262.TemporalStringSum
