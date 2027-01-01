import Test262TemporalNumeric
import FlowTemporalCalendarEntry

/-!
The ordinary entry paths are shared with calendar argument calls.
The plain-time bag path performs member lookup before allocation,
then checks the receiver and reads both fields on the extended heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNumericComposition
open Objects Objects.Temporal TemporalNumeric
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j : ObjectId} {a : Attempt} {b : Option Fixture}
  {strict : Bool} {p : TemporalNumeric.Program} {xs ys : List Attempt} {k : Like.Route}


open TemporalWorld (slot allocate allocate_iff)
open TemporalInvalidComposition (member member_step gate gate_step)
open TemporalCalendarComposition (enter enter_iff enter_preserves)

def plainTime (j : ObjectId) (x : V) : Code S Unit :=
  seq (slot j (key "timeZone") (str "UTC")) <|
    seq (ensure (decide (ISO.Bounds.zoneKey (ascii "UTC") = some none))) <|
    slot j (key "plainTime") x

theorem plainTime_iff : Runs sys (plainTime j x) w () t ↔ ReadTime w j x ∧ w = t := by
  rw [plainTime,read_step,test_step,decide_eq_true_eq,TemporalWorld.checked_iff]
  constructor
  · exact fun ⟨tz,utc,time,eq⟩ => ⟨.utc tz utc time,eq⟩
  · rintro ⟨ok,eq⟩
    cases ok with | utc tz utc time => exact ⟨tz,utc,time,eq⟩

def bagCall (r : Realm) (s : Site) (i : ObjectId) (x : V) : Code S Unit :=
  seq (ensure (decide (s.op = .toZonedDateTime ∧ s.family = .date))) <|
    seq (member r s i) <|
      (allocate (bag r x)).bind fun j =>
        seq (gate s i [.object j]) (plainTime j x)

theorem bag_iff : Runs sys (bagCall r s i x) w () t ↔ Entry r s w i x .plainTimeBag t := by
  rw [bagCall,test_step,decide_eq_true_eq,member_step,Runs.bind_iff]
  constructor
  · rintro ⟨⟨op,family⟩,lookup,_,u,fresh,rest⟩
    obtain ⟨rfl,rfl⟩ := allocate_iff.mp fresh
    rw [gate_step,plainTime_iff] at rest
    obtain ⟨accepted,read,rfl⟩ := rest
    exact .time op family lookup rfl accepted read
  · intro ok
    cases ok with
    | regular h => cases h
    | time op family lookup eq accepted read =>
      exact ⟨⟨op,family⟩,lookup,_,t,allocate_iff.mpr ⟨rfl,eq.symm⟩,
        gate_step.mpr ⟨accepted,plainTime_iff.mpr ⟨read,rfl⟩⟩⟩

def entry (r : Realm) (s : Site) (i : ObjectId) (x : V) (a : Attempt) : Code S Unit :=
  match a with
  | .plainTimeBag => bagCall r s i x
  | .direct | .receiver | .compare .. | .offset .. => enter r s i x a

theorem entry_iff : Runs sys (entry r s i x a) w () t ↔ Entry r s w i x a t := by
  cases a with
  | plainTimeBag => exact bag_iff
  | _ =>
    rw [entry,enter_iff]
    exact ⟨Entry.regular,fun ok => by cases ok with | regular call => exact call⟩

theorem entry_frame (ok : Entry r s w i x a t) : w.extendsHeap t := by
  cases ok with
  | regular call => exact enter_preserves call
  | time _ _ _ eq _ _ => cases eq; exact World.push_preserves _ _ _

end JsProof.Test262.TemporalNumericComposition
