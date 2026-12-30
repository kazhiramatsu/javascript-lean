import Test262TemporalTransferStore

/-!
Separate unsupported input, rejection, formatting and fresh zoned
allocation. Only an actual RangeError with its inherited constructor
can discharge an assert.throws call.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTransfer
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Transfer (Method classify epoch ready suffix six)
open Objects.Temporal.ZoneString (Zone Verdict label)
open ISO.Bounds (zoneNS)
open GeneratorMeta (V key ascii)
open TemporalZone (Expected Form Action Zones)
open TemporalInvalid (text)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TemporalInvalid (Realm)

variable {S : Type} {w t u : World S} {r : Realm} {e : Endpoints} {m : Method}
  {s : Bool} {p : Program} {v : Option Payload} {i j : ObjectId} {x : Text}

theorem some_hit {α : Type} {o : Option α} {f : α → Bool} (ok : o.any f = true) :
    ∃ a, o = some a ∧ f a = true := by
  cases o with
  | none => cases ok
  | some x => exact ⟨x,rfl,ok⟩

inductive Observation (s : Bool) (r : Realm) (e : Endpoints) (m : Method)
    (v : Option Payload) (x : Text) (w t : World S) : Action → Prop where
  | rejected : classify m x = some (.invalid why) → TemporalInvalid.Caught r w t →
      Observation s r e m v x w t .raises
  | received : classify m x = some (.valid z) → ZoneString.bounded z →
      Zoned s r e m v z name (Expected.value x expected) w t →
      Observation s r e m v x w t (.observed name expected)
  | rendered : m = .format → classify m x = some (.valid z) → ZoneString.bounded z →
      Formatted s r v z name (Expected.value x expected) w t →
      Observation s r e m v x w t (.observed name expected)

variable {z : Zone} {a : Action} {expected : Expected}

theorem held (s : Bool) (name : String) (use : m = .format) (good : ready m v = true)
    (tag : classify m x = some (.valid z)) (ok : accepted m v x expected z = true) :
    ∃ t, Observation s r e m v x w t (.observed name expected) ∧ w.extendsHeap t := by
  rw [accepted,ite_eq_left use] at ok
  obtain ⟨out,val,correct⟩ := some_hit ok
  obtain ⟨⟨n,c,rfl,localTime,rfl⟩,tail⟩ := Transfer.formatted val
  have valid := (ready_owner good).2
  obtain ⟨j,t,made,stored⟩ := World.created w r.prototype valid
  have expect := of_decide_eq_true correct
  exact ⟨_,.rendered use tag (Transfer.bounded tag)
    ⟨n,c,j,rfl,noRound _,made,stored,localTime,bound _ _ _,expect,expect.symm.trans tail⟩,
    stored.2.2.2.2.2.2⟩

theorem allocated (s : Bool) (name : String) (use : m ≠ .format)
    (tag : classify m x = some (.valid z)) (ok : accepted m v x expected z = true)
    (live : Live r e m w) :
    ∃ t, Observation s r e m v x w t (.observed name expected) ∧ w.extendsHeap t := by
  rw [accepted,ite_eq_right use] at ok
  obtain ⟨n,val,correct⟩ := some_hit ok
  rw [Bool.and_eq_true,decide_eq_true_eq] at correct
  obtain ⟨j,t,made,stored⟩ := World.created (v := .zonedUTC n) w r.prototype correct.1
  have ext := stored.2.2.2.2.2.2
  refine ⟨_,.received tag (Transfer.bounded tag)
    ⟨n,j,Transfer.coordinate val,made,stored,bound _ _ _,correct.2,?_⟩,ext⟩
  exact fun zs => ⟨getter (live.preserved ext) stored zs,fun _ ne => TemporalZone.frame _ _ ne⟩

theorem observe (s : Bool) (live : Live r e m w) (good : ready m v = true)
    (ok : test m v a x = true) :
    ∃ t, Observation s r e m v x w t a ∧ w.extendsHeap t := by
  unfold test at ok
  cases tag : classify m x with
  | none => rw [tag] at ok; cases a <;> cases ok
  | some result =>
    rw [tag] at ok
    cases result with
    | invalid why =>
      cases a with
      | raises =>
        obtain ⟨t,failed,pres⟩ := exception live
        exact ⟨t,.rejected tag failed,pres⟩
      | _ => cases ok
    | valid z =>
      cases a with
      | observed name expected =>
        change accepted m v x expected z = true at ok
        by_cases use : m = .format
        · exact held s name use good tag ok
        · exact allocated s name use tag ok live
      | _ => cases ok

end JsProof.Test262.TemporalTransfer
