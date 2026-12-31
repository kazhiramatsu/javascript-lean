import Test262TemporalRelativeCalendarValue

/-!
Evaluate all pairs before iterating. Read length and indexed values from the live outer array and the two-element arrays after every heap extension, including the fresh error allocations.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeCalendar
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site)
open TemporalTypes (Part Fault TypeErrorInfo Global)
open TemporalRelativeReject (Action Method Operands)
open TemporalRelativeShape (Installed Bound Call)
open TemporalWrong (Library Blank Prototype Make Sample Row)
open GeneratorMeta (V key ascii)
open Like (Target)
variable {S : Type} {w t v z : World S} {i j k fn g : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {a : Action} {strict : Bool} {x : V}

open TemporalCalendar (Open)
open TemporalWrong (Evaluate)

def typed (row : Row) := supported row.sample

def Unpacked (w : World S) (x : V) := ∃ y label, Open w y (some label) x ∧ Other w y

theorem rows {items : List Row} (h : Scope r e fn a w) (good : items.all typed = true) :
    ∃ xs z, Evaluate r w items xs z ∧ xs.length = items.length ∧ w.extendsHeap z ∧
      ∀ x ∈ xs, ∀ v, z.extendsHeap v → Unpacked v x := by
  induction items generalizing w with
  | nil => exact ⟨_,_,.empty,rfl,World.unchanged _,fun _ mem => by cases mem⟩
  | cons row items ih =>
    rw [List.all_cons,Bool.and_eq_true] at good
    obtain ⟨y,u,makeValue,other,wu⟩ := make (s := row.sample) h good.1
    obtain ⟨x,t,pair,view,ut⟩ := TemporalCalendar.wrap r u y (some row.label)
    have wt := World.append wu ut
    obtain ⟨xs,z,more,len,tz,read⟩ := ih (h.keep wt) good.2
    refine ⟨_,_,.cons makeValue pair more,congrArg Nat.succ len,World.append wt tz,?_⟩
    intro item mem v zv
    cases mem with
    | head => exact ⟨y,_,view _ (World.append tz zv),other.later (World.append ut (World.append tz zv))⟩
    | tail _ after => exact read _ after _ zv

def nonempty (items : List Row) :=
  !items.isEmpty && decide (items.length ≤ Arrays.maxLength) && items.all typed

def ForEach (r : Realm) (items : List Row) (step : TemporalTypes.Action S) (w z : World S) :=
  items.isEmpty = false ∧ ∃ xs t arr v, Evaluate r w items xs t ∧ xs.length = items.length ∧
    TemporalTypes.Literal r t xs arr v ∧ TemporalTypes.Walk step arr xs.length v 0 xs z

theorem each {step : TemporalTypes.Action S} {items : List Row}
    (h : Scope r e fn a w) (valid : nonempty items = true)
    (invoke : ∀ x v, w.extendsHeap v → Unpacked v x → ∃ z, step x v z ∧ v.extendsHeap z) :
    ∃ z, ForEach r items step w z ∧ w.extendsHeap z := by
  rw [nonempty,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at valid
  obtain ⟨xs,t,literal,len,wt,read⟩ := rows h valid.2
  have small : xs.length ≤ Arrays.maxLength := by rw [len];exact valid.1.2
  obtain ⟨arr,v,made,dense,tv⟩ := TemporalTypes.literal r t small
  have all : TemporalInfinity.Along step xs v := by
    intro x mem u vu
    have tu := World.append tv vu
    exact invoke x u (World.append wt tu) (read x mem u tu)
  obtain ⟨z,walk,vz⟩ := TemporalWrong.walk all dense
  exact ⟨z,⟨valid.1.1,_,t,arr,v,literal,len,made,walk⟩,World.append wt (World.append tv vz)⟩

end JsProof.Test262.TemporalRelativeCalendar
