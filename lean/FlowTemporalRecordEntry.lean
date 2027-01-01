import FlowTemporalInvalidMember
import FlowTemporalTextConvert
import FlowTemporalEvaluateCore
import Test262TemporalRecord

/-!
Entry of a Temporal operation receiving an ordinary calendar record.
In a comparison the other expression is evaluated before the conversion.
Its payload is copied first only if the record is the second argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRecordComposition
open Objects Objects.Temporal TemporalRecord
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalid (Site Realm Fixture Attempt Operand Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalInfinity (Sequence)
open GeneratorMeta (V key ascii)
open Values (Text Datum)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z y m : World S} {r : Realm} {e : TypeErrorInfo}
  {s : Site} {i j fn : ObjectId} {f : Family} {xs : Bag} {id : Text} {val : ISO.Reading}
  {helpers strict : Bool} {p : TemporalRecord.Program} {a : Attempt} {b : Option Fixture}
  {step : TemporalRecord.Step} {answer : ISO.Result} {test : Assertion}

open TemporalInvalidComposition (member member_step gate gate_iff ready ready_iff operand
  operand_iff prior prior_iff)

def compatible (r : Realm) (f : Family) (i : ObjectId) (payload : Option Payload) : Code S Unit :=
  seq (ready r f i) (.read fun w => ensure (decide (w.internal i = payload)))

theorem compatible_iff {payload : Option Payload} :
    Runs sys (compatible r f i payload) w () t ↔
      Ready r w f i ∧ w.internal i = payload ∧ w = t := by
  rw [compatible,seq_iff]
  constructor
  · rintro ⟨_,valid,after⟩
    obtain ⟨ok,rfl⟩ := ready_iff.mp valid
    rw [Runs.read_iff,ensure_iff,decide_eq_true_eq] at after
    exact ⟨ok,after⟩
  · rintro ⟨ok,hit,rfl⟩
    exact ⟨_,ready_iff.mpr ⟨ok,rfl⟩,.read (ensure_iff.mpr ⟨decide_eq_true hit,rfl⟩)⟩

def entry (r : Realm) (s : Site) (b : Option Fixture) (i j : ObjectId) : Attempt → Code S Unit
  | .direct => ensure (decide (s.op = .fromString))
  | .receiver => seq (ensure s.op.proto) <| seq (member r s i) <|
      seq (compatible r s.family i (other b .bound)) (gate s i [.object j])
  | .compare first x => seq (ensure (decide (s.op = .compare))) <|
      (operand r i x).bind fun k => seq (compatible r s.family k (other b x)) (prior r k first)
  | .offset _ | .plainTimeBag => .blocked "not a calendar record operation"

theorem entry_iff : Runs sys (entry r s b i j a) w () t ↔ Entry r s b w i j a t := by
  cases a with
  | direct =>
    rw [entry,ensure_iff,decide_eq_true_eq]
    exact ⟨fun ⟨op,eq⟩ => (by cases eq; exact .direct op),
      fun h => by cases h with | direct op => exact ⟨op,rfl⟩⟩
  | receiver =>
    rw [entry,test_step,member_step,seq_iff]
    constructor
    · rintro ⟨proto,found,_,ok,entered⟩
      obtain ⟨ready,hit,rfl⟩ := compatible_iff.mp ok
      obtain ⟨valid,rfl⟩ := gate_iff.mp entered
      exact .member proto found ready hit valid
    · intro h
      cases h with
      | member proto found live hit entered =>
        exact ⟨proto,found,_,compatible_iff.mpr ⟨live,hit,rfl⟩,gate_iff.mpr ⟨entered,rfl⟩⟩
  | compare first x =>
    rw [entry,test_step,decide_eq_true_eq,Runs.bind_iff]
    constructor
    · rintro ⟨op,_,_,eval,after⟩
      obtain ⟨_,ok,run⟩ := seq_iff.mp after
      obtain ⟨ready,hit,rfl⟩ := compatible_iff.mp ok
      exact .compare op (operand_iff.mp eval) ready hit ((prior_iff ready).mp run)
    · intro h
      cases h with
      | compare op eval live hit before =>
        exact ⟨op,_,_,operand_iff.mpr eval,seq_iff.mpr
          ⟨_,compatible_iff.mpr ⟨live,hit,rfl⟩,(prior_iff live).mpr before⟩⟩
  | offset | plainTimeBag =>
    rw [entry]
    exact ⟨(fun bad => by cases bad),fun bad => by cases bad⟩

theorem entry_frame (h : Entry r s b w i j a t) : w.extendsHeap t := by
  cases h with
  | direct | member => exact World.unchanged _
  | compare _ eval _ _ before =>
    exact World.append (TemporalInvalidComposition.operand_preserves eval)
      (TemporalInvalidComposition.prior_preserves before)

end JsProof.Test262.TemporalRecordComposition
