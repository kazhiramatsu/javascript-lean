import FlowTemporalZoneSeries
import FlowTemporalTypesSamples
import FlowTemporalStringLoopPrefix

/-!
The stand-alone case has no array. The forEach case takes one length
snapshot, checks each index in sequence, and keeps changes to both state
components. The for-of case will instead read length on each pull.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneComposition
open Objects Objects.Temporal
open Values (Text Number)
open TemporalZone (Expected Form Action Zones)
open Objects.Temporal.ZoneString (Zone Verdict label)
open GeneratorMeta (V key ascii num)
open TemporalInvalid (text)
open Flow (Runs)
variable {S A B : Type} {w t u h : World S} {i j k n m : Nat}
  {zs zt zu : Zones} {r : TemporalInvalid.Realm} {strict : Bool} {global : Object}
  {x y : Text} {xs ys : List Text} {z : Zone}
open TemporalInfinity (Series Sequence ForEach Step element)
variable {body : A → Plan S} {act : Step S A} {as bs : List A}


open TemporalInvalidComposition (test_step read_step)
open TemporalWorld (slot ensure checked_iff)
open TemporalTypesComposition (array array_iff array_keeps)
open Assign (lengthKey indexKey)

def plain (body : A → Plan S) (as : List A) : Plan S :=
  series (fun _ _ => .done ()) body 0 as

theorem plain_iff (ok : ∀ x, Models (body x) (act x)) :
    Models (plain body as) (Sequence act as) := by
  refine series_iff ?_ ok
  intro w t k x
  rw [Runs.done_iff,and_iff_right rfl,and_iff_right trivial]

theorem plain_append : Trace (plain body (as ++ bs)) w zs () t zt ↔
    ∃ u zu, Trace (plain body as) w zs () u zu ∧ Trace (plain body bs) u zu () t zt := by
  have independent (k : Nat) (xs : List A) :
      series (fun _ _ => .done ()) body k xs = plain body xs := by
    induction xs generalizing k with
    | nil => rfl
    | cons y ys ih =>
      unfold plain
      rw [series,series,ih (k+1),ih (0+1)]
  unfold plain
  rw [series_append,independent (0+as.length) bs]
  rfl

def index (i n : Nat) (k : Nat) (x : Text) : TemporalWorld.Code S Unit :=
  TemporalWorld.seq (ensure (decide (k < n))) (slot i (indexKey k) (text x))

theorem index_iff : Reads (S:=S) (index i n) (element text i n) := by
  intro w t k x
  rw [index,test_step,decide_eq_true_eq,checked_iff,element,and_assoc]

def each (r : TemporalInvalid.Realm) (body : Text → Plan S) (xs : List Text) : Plan S :=
  (lift (array r (xs.map text))).bind fun i =>
    seq (lift (slot i lengthKey (num xs.length))) <|
      series (index i xs.length) body 0 xs

theorem each_iff {body : Text → Plan S} {act : Step S Text}
    (ok : ∀ x, Models (body x) (act x)) : Models (each r body xs) (ForEach r text act xs) := by
  constructor
  · intro w zs t zt h
    obtain ⟨i,u,_,made,tail⟩ := bind_iff.mp h
    obtain ⟨arr,rfl⟩ := lift_iff.mp made
    obtain ⟨size,run⟩ := (lifted_step checked_iff).mp tail
    obtain ⟨steps,ext⟩ := (series_iff index_iff ok).sound run
    have actual := array_iff.mp arr
    exact ⟨⟨i,u,actual,size,steps⟩,chain (unchangedLabels (array_keeps actual) _) ext⟩
  · intro w zs t h
    obtain ⟨i,u,arr,size,steps⟩ := h
    obtain ⟨zt,run⟩ := (series_iff index_iff ok).complete (zs:=zs) steps
    exact ⟨zt,bind_iff.mpr ⟨i,u,zs,lift_iff.mpr ⟨array_iff.mpr arr,rfl⟩,
      (lifted_step checked_iff).mpr ⟨size,run⟩⟩⟩

end JsProof.Test262.TemporalZoneComposition
