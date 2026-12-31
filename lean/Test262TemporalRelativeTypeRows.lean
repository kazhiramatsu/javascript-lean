import Test262TemporalRelativeTypeCondition

/-!
The first table contains only primitive expressions. Preserve its labels and evaluate each expression into the actual dense pair before invoking the arrow. Constructor choice and failure both depend on the value obtained by destructuring.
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

open TemporalCalendar (Open)
open TemporalWrong (Evaluate)
open Values (Datum)

def Pulled (w : World S) (x : V) :=
  ∃ y label, Open w (.primitive y) (some label) x ∧ allowedValue y = true

theorem evaluate {items : List Row} (r : Realm) (w : World S) (good : items.all scalar = true) :
    ∃ xs z, Evaluate r w items xs z ∧ xs.length = items.length ∧ w.extendsHeap z ∧
      ∀ x ∈ xs, ∀ v, z.extendsHeap v → Pulled v x := by
  induction items generalizing w with
  | nil => exact ⟨_,_,.empty,rfl,World.unchanged _,fun _ mem => by cases mem⟩
  | cons row items ih =>
    rw [List.all_cons,Bool.and_eq_true] at good
    obtain ⟨sample,label⟩ := row
    obtain ⟨ok,rest⟩ := good
    cases sample with
    | scalar d =>
      obtain ⟨x,t,pair,view,wt⟩ := TemporalCalendar.wrap r w (.primitive d) (some label)
      obtain ⟨xs,z,more,len,tz,read⟩ := ih t rest
      refine ⟨_,_,.cons .scalar pair more,congrArg Nat.succ len,World.append wt tz,?_⟩
      intro item mem v zv
      cases mem with
      | head => exact ⟨d,_,view _ (World.append tz zv),ok⟩
      | tail _ after => exact read _ after _ zv
    | _ => cases ok

def primitives (items : List Row) :=
  !items.isEmpty && decide (items.length ≤ Arrays.maxLength) && items.all scalar

theorem first {items} (strict : Bool) (h : Context r e fn a d i w) (ok : Needs a d)
    (valid : primitives items = true) :
    ∃ z, TemporalRelativeCalendar.ForEach r items (Line strict r e fn a d i) w z ∧
      w.extendsHeap z := by
  rw [primitives,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at valid
  obtain ⟨xs,t,rows,len,wt,read⟩ := evaluate r w valid.2
  have small : xs.length ≤ Arrays.maxLength := by rw [len];exact valid.1.2
  obtain ⟨arr,v,made,dense,tv⟩ := TemporalTypes.literal r t small
  have all : TemporalInfinity.Along (Line strict r e fn a d i) xs v := by
    intro x mem u vu
    have tu := World.append tv vu
    obtain ⟨y,label,view,checked⟩ := read x mem u tu
    obtain ⟨z,line,uz⟩ := result strict (h.keep (World.append wt tu)) ok checked
    exact ⟨z,⟨_,_,view,line⟩,uz⟩
  obtain ⟨z,walk,vz⟩ := TemporalWrong.walk all dense
  exact ⟨z,⟨valid.1.1,_,t,arr,v,rows,len,made,walk⟩,World.append wt (World.append tv vz)⟩

end JsProof.Test262.TemporalRelativeType
