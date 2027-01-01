import FlowTemporalInvalidArray
import FlowTemporalInvalidCompare

/-!
Member access follows the prototype chain with the original receiver.
The receiver gate admits every continuation precisely when the slot
check holds. A plain-time bag is allocated after lookup and before
entry, and both properties are read from the resulting world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInvalidComposition
open Objects Objects.Temporal TemporalInvalid
open Values (Text)
open GeneratorMeta (V key num str)
open IntrinsicOwn (Reads HasSlot)
open TemporalWorld
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u : World S}
  {r : TemporalInvalid.Realm} {s : Site} {strict : Bool}
  {p : TemporalInvalid.Program} {v : V} {i j a : ObjectId} {x : Text}

variable {args : List V}

def member (r : TemporalInvalid.Realm) (s : Site) (i : ObjectId) : Code S Unit :=
  checkAt 2 i (key s.op.name) (.object r.fn)

theorem member_step {A : Type} {value : A} {f : Code S A} :
    Runs sys (seq (member r s i) f) w value t ↔
    MemberLookup r s w i ∧ Runs sys f w value t := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,test,tail⟩
    obtain ⟨lookup,rfl⟩ := checkAt_iff.mp test
    exact ⟨lookup,tail⟩
  · rintro ⟨lookup,tail⟩
    exact ⟨_,checkAt_iff.mpr ⟨lookup,rfl⟩,tail⟩

def gate (s : Site) (i : ObjectId) (args : List V) : Code S Unit :=
  .read fun w =>
    match enter w.slots (.require s.family) (.object i) args w.heap
        (fun _ _ h => some (.normal (),h)) with
    | some (.normal (),_) => .done ()
    | _ => .blocked "Temporal receiver failed its internal-slot check"

theorem gate_iff : Runs sys (gate s i args) w () t ↔ Enters s w i args ∧ w = t := by
  rw [gate,Runs.read_iff]
  constructor
  · intro ran
    cases hit : w.slots i s.family with
    | false =>
      rw [enter,Gate.allows,carries,hit] at ran
      cases ran
    | true =>
      rw [accepted hit] at ran
      cases ran
      exact ⟨fun _ k => accepted hit _ _ k,rfl⟩
  · rintro ⟨ok,rfl⟩
    rw [ok]
    exact .done

theorem gate_step {f : Code S Unit} :
    Runs sys (seq (gate s i args) f) w () t ↔ Enters s w i args ∧ Runs sys f w () t := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,test,tail⟩
    obtain ⟨ok,rfl⟩ := gate_iff.mp test
    exact ⟨ok,tail⟩
  · rintro ⟨ok,tail⟩
    exact ⟨_,gate_iff.mpr ⟨ok,rfl⟩,tail⟩

def bagReads (j : ObjectId) (x : Text) : Code S Unit :=
  seq (slot j (key "timeZone") (str "UTC")) (slot j (key "plainTime") (text x))

theorem bagReads_iff : Runs sys (bagReads j x) w () t ↔ BagFields w j x ∧ w = t := by
  rw [bagReads,read_step,checked_iff]
  exact ⟨fun ⟨tz,pt,eq⟩ => ⟨⟨tz,pt⟩,eq⟩,fun ⟨b,eq⟩ => ⟨b.timeZone,b.plainTime,eq⟩⟩

def plainTime (r : TemporalInvalid.Realm) (s : Site) (i : ObjectId) (x : Text) : Code S Unit :=
  seq (ensure (decide (s.op = .toZonedDateTime ∧ s.family = .date)))
    (seq (member r s i) ((allocate (bag r x)).bind fun j =>
      seq (gate s i [.object j]) (bagReads j x)))

theorem plainTime_iff : Runs sys (plainTime r s i x) w () t ↔
    Invoked r s i x w .plainTimeBag t := by
  rw [plainTime,test_step,decide_eq_true_eq,member_step,Runs.bind_iff]
  constructor
  · rintro ⟨⟨op,family⟩,lookup,_,_,made,tail⟩
    obtain ⟨rfl,rfl⟩ := allocate_iff.mp made
    obtain ⟨entered,read⟩ := gate_step.mp tail
    obtain ⟨got,rfl⟩ := bagReads_iff.mp read
    exact .plainTimeBag op family lookup rfl entered got
  · intro call
    cases call with
    | plainTimeBag op family lookup eq entered got =>
      subst t
      exact ⟨⟨op,family⟩,lookup,_,_,allocate_iff.mpr ⟨rfl,rfl⟩,
        gate_step.mpr ⟨entered,bagReads_iff.mpr ⟨got,rfl⟩⟩⟩

end JsProof.Test262.TemporalInvalidComposition
