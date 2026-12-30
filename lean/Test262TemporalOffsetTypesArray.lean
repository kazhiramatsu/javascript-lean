import Test262TemporalOffsetTypesCall

/-!
Evaluate every array element once and read it from the same indexed
property on every inner pass. In particular the Symbol and empty object
retain their identities when the offset option changes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOffsetTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Caught Fault Part)
open TemporalCalendar (Sample Make)
open TemporalRound (Held Created Point)
open GeneratorMeta (V key ascii)
open TemporalZoneTypes (Plain Encoded encoded)
variable {S : Type} {w t u z : World S} {r : Realm} {te : TypeErrorInfo}
  {b : Entry} {p : Program} {strict : Bool} {v : V} {x : Text} {opt : Option Text}
  {i j k : ObjectId} {m : Method} {a : TemporalZoneBag.Kind} {fn : ObjectId}

open TemporalInfinity (element Series Along)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (lengthKey)

variable {xs : List Sample} {vs : List V} {nested : Bool}

inductive Evaluated (r : Realm) : World S → List Sample → List V → World S → Prop where
  | nil {w : World S} : Evaluated r w [] [] w
  | cons {w u t : World S} {a : Sample} {x : V} {as_ : List Sample} {rest : List V} :
      Make r w a x u → Evaluated r u as_ rest t → Evaluated r w (a::as_) (x::rest) t

def Safe (r : Realm) (nested : Bool) (w : World S) (vs : List V) :=
  ∀ v, v ∈ vs → ∀ t, w.extendsHeap t → Rejected t r nested v ∧ Labelable v

theorem evaluate (r : Realm) (w : World S) (ok : xs.all (admitted nested) = true)
    (labels : xs.all labelOK = true) :
    ∃ vs t, Evaluated r w xs vs t ∧ vs.length = xs.length ∧ Safe r nested t vs ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨[],w,.nil,rfl,(fun _ mem => by cases mem),World.unchanged _⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok labels
    obtain ⟨v,u,made,wu⟩ := TemporalCalendar.make r w x
    obtain ⟨vs,t,built,size,safe,ut⟩ := ih u ok.2 labels.2
    refine ⟨_,_,.cons made built,congrArg Nat.succ size,?_,World.append wu ut⟩
    intro y mem z tz
    cases mem with
    | head => exact ⟨(rejected made ok.1).more (World.append ut tz),possibleLabel made labels.1⟩
    | tail _ later => exact safe y later z tz

def Inner (strict : Bool) (r : Realm) (te : TypeErrorInfo) (fn : ObjectId)
    (b : Entry) (i j k : ObjectId) (vs : List V) (opt : Option Text) (w t : World S) :=
  Reads w.heap k lengthKey (.primitive (.number (.ofNat vs.length))) ∧
    Series (Body strict r te fn b i j opt) (element id k vs.length) w 0 vs t

theorem sameValues (args : List V) : args.map id = args := by
  induction args with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons,ih];rfl

theorem inner (strict : Bool) (h : Home r te fn b w) (pair : Bound r b i j w)
    (mode : Allowed b opt) (safe : Safe r b.nested w vs)
    (slots : Available w k vs.length 0 vs) :
    ∃ t, Inner strict r te fn b i j k vs opt w t ∧ w.extendsHeap t := by
  have each : Along (Body strict r te fn b i j opt) vs w := by
    intro v mem z more
    obtain ⟨bad,shown⟩ := safe v mem _ more
    exact body strict (h.keep more) (pair.more more) mode bad shown
  have values : Available w k vs.length 0 (vs.map id) := by rw [sameValues];exact slots
  obtain ⟨t,run,more⟩ := TemporalInfinity.elements each values
  exact ⟨_,⟨(slots.2 _ (World.unchanged _)).1,run⟩,more⟩

end JsProof.Test262.TemporalOffsetTypes
