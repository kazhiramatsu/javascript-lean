import Test262TemporalOffsetTypesArray

/-!
Allocate offsetOptions before badOffsets, then preserve both arrays
during the nested forEach calls. The other methods use a single pass.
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
open TemporalInvalid (text)
open IntrinsicOwn (Reads)
open Assign (lengthKey)

def Declare (r : Realm) (p : Program) (w : World S) (a : ObjectId) (t : World S) : Prop :=
  if p.entry.nested then TemporalTypes.Literal r w (p.options.map text) a t else w = t

def Outer (strict : Bool) (r : Realm) (te : TypeErrorInfo) (fn : ObjectId)
    (p : Program) (i j a k : ObjectId) (vs : List V) (w t : World S) : Prop :=
  let run := Inner strict r te fn p.entry i j k vs
  if p.entry.nested then
    Reads w.heap a lengthKey (.primitive (.number (.ofNat p.options.length))) ∧
    Series (fun x => run (some x)) (element text a p.options.length) w 0 p.options t
  else run none w t

theorem declaration (r : Realm) (w : World S) (ok : modes p.entry p.options = true) :
    ∃ a t, Declare r p w a t ∧ w.extendsHeap t ∧ (p.entry.nested = true →
      Available t a p.options.length 0 (p.options.map text)) := by
  cases nested : p.entry.nested with
  | false => exact ⟨0,w,by rw [Declare,nested];rfl,World.unchanged _,fun no => by cases no⟩
  | true =>
    rw [modes,ite_eq_left nested,Bool.and_eq_true,decide_eq_true_eq] at ok
    have small : (p.options.map text).length ≤ Arrays.maxLength := by rw [List.length_map];exact ok.1.2
    obtain ⟨a,t,arr,slots,more⟩ := TemporalTypes.literal r w small
    rw [List.length_map] at slots
    exact ⟨a,t,by rw [Declare,ite_eq_left nested];exact arr,more,fun _ => slots⟩

theorem outer {a : ObjectId} {vs : List V} (strict : Bool) (h : Home r te fn p.entry w)
    (pair : Bound r p.entry i j w) (safe : Safe r p.entry.nested w vs)
    (slots : Available w k vs.length 0 vs) (good : modes p.entry p.options = true)
    (items : p.entry.nested = true → Available w a p.options.length 0 (p.options.map text)) :
    ∃ t, Outer strict r te fn p i j a k vs w t ∧ w.extendsHeap t := by
  unfold Outer
  dsimp only
  cases eq : p.entry.nested with
  | false =>
    have mode : Allowed p.entry none := by
      intro no
      rw [no] at eq
      cases eq
    exact inner strict h pair mode safe slots
  | true =>
    rw [modes,ite_eq_left eq,Bool.and_eq_true] at good
    have run : Along (fun x => Inner strict r te fn p.entry i j k vs (some x)) p.options w := by
      intro x mem t wt
      have allowed : Allowed p.entry (some x) :=
        ⟨of_decide_eq_true eq,TemporalTable.eachOfAll good.2 x mem⟩
      exact inner strict (h.keep wt) (pair.more wt) allowed
        (fun v ok _ more => safe v ok _ (World.append wt more)) (slots.later wt)
    have data := items eq
    obtain ⟨t,steps,ext⟩ := TemporalInfinity.elements run data
    exact ⟨_,⟨(data.2 _ (World.unchanged _)).1,steps⟩,ext⟩

end JsProof.Test262.TemporalOffsetTypes
