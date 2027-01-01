import FlowTemporalShiftSeriesFrame
import Test262TemporalDurationGraph

/-!
Recover the epoch read from the receiver before comparing the expected BigInt.
The original Epoch.access allows either an accessor supplied with that return
value or a data descriptor already holding that value. Preserve both cases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationGraphComposition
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
open TemporalDurationString (Make Stored Ambient Expect Observed Converted Invocation Epoch
  epoch getter Left Compared Env)
variable {expected : Expect} {result : TemporalDurationString.Result} {e : Env}

abbrev timeKey := key "epochNanoseconds"
abbrev big (n : Int) : V := .primitive (.big n)

def slotEpoch (w : World S) (f : Family) (i : ObjectId) : Option Int :=
  if w.slots i f then (w.internal i).bind epoch else none

theorem slot_epoch_iff :
    slotEpoch w f i = some n ↔
    enter w.slots (.require f) (.object i) [] w.heap (getter w) =
      some (.normal (big n),w.heap) := by
  rw [slotEpoch]
  cases ok : w.slots i f with
  | false =>
    rw [enter,Gate.allows,carries,ok]
    exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | true =>
    rw [accepted ok,getter]
    cases w.internal i <;> simp only [ite_true,_root_.Bind.bind,Option.bind]
    · exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
    rename_i x
    cases epoch x <;> exact ⟨fun h => (by cases h <;> rfl),fun h => by cases h <;> rfl⟩

def reports (n : Int) : Option Descriptor → Bool
  | some (.accessor (some _) ..) => true
  | some (.data x ..) => decide (x = big n)
  | _ => false

def Responds (w : World S) (i : ObjectId) (n : Int) :=
  ∃ g, ∀ call : Calls S, call g (.object i) [] w.heap = (.normal (big n),w.heap) →
    Get call w.heap i timeKey (.object i) 2 (.normal (big n),w.heap)

private theorem read_iff {desc : Option Descriptor} :
    reports n desc = true ↔
      ∃ g, ∀ call : Calls S, call g (.object i) [] w.heap = (.normal (big n),w.heap) →
        Objects.Read call w.heap (.object i) desc (.normal (big n),w.heap) := by
  constructor
  · intro ok
    cases desc with
    | none => cases ok
    | some descriptor =>
      cases descriptor with
      | data x w' e c =>
        rw [reports,decide_eq_true_eq] at ok
        subst x
        exact ⟨0,fun _ _ => .data⟩
      | accessor g _ _ _ =>
        cases g with
        | none => cases ok
        | some g =>
          refine ⟨g,?_⟩
          intro call hit
          rw [← hit]
          exact .getter
  · rintro ⟨_,access⟩
    have result := access (fun _ _ _ h => (.normal (big n),h)) rfl
    cases result with
    | data => exact decide_eq_true rfl
    | getter => rfl

theorem responds_iff :
    (∃ hit, search w.heap i timeKey 2 = some hit ∧ reports n (hit.map Found.descriptor) = true) ↔
      Responds w i n := by
  constructor
  · rintro ⟨hit,found,ok⟩
    obtain ⟨g,read⟩ := (read_iff (w := w) (i := i)).mp ok
    exact ⟨g,fun call eq => ⟨hit,search_iff.mpr found,read call eq⟩⟩
  · rintro ⟨g,read⟩
    obtain ⟨hit,found,_⟩ := read (fun _ _ _ h => (.normal (big n),h)) rfl
    refine ⟨hit,search_iff.mp found,(read_iff (w := w) (i := i)).mpr ⟨g,?_⟩⟩
    intro call eq
    obtain ⟨_,other,done⟩ := read call eq
    cases Option.some.inj ((search_iff.mp found).symm.trans (search_iff.mp other))
    exact done

def readEpoch (f : Family) (i : ObjectId) : Code S Int :=
  seq (ensure (TemporalGetter.registered "epochNanoseconds" (TemporalAPI.getters f.name))) <|
    .read fun w =>
      (pick (search w.heap i timeKey 2)).bind fun hit =>
        (pick (slotEpoch w f i)).bind fun n =>
          seq (ensure (reports n (hit.map Found.descriptor))) (.done n)

theorem epoch_iff : Flow.Runs sys (readEpoch f i) w n t ↔ Epoch w f i n ∧ w = t := by
  rw [readEpoch,test_step,Flow.Runs.read_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨listed,hit,_,first,rest⟩
    obtain ⟨found,rfl⟩ := pick_iff.mp first
    obtain ⟨_,_,read,tail⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨value,rfl⟩ := pick_iff.mp read
    obtain ⟨ok,done⟩ := test_step.mp tail
    cases done
    exact ⟨⟨listed,responds_iff.mp ⟨hit,found,ok⟩,slot_epoch_iff.mp value⟩,rfl⟩
  · rintro ⟨ok,rfl⟩
    obtain ⟨hit,found,report⟩ := responds_iff.mpr ok.access
    exact ⟨ok.reported,hit,_,pick_iff.mpr ⟨found,rfl⟩,Flow.Runs.bind_iff.mpr
      ⟨n,_,pick_iff.mpr ⟨slot_epoch_iff.mpr ok.value,rfl⟩,test_step.mpr ⟨report,.done⟩⟩⟩

end JsProof.Test262.TemporalDurationGraphComposition
