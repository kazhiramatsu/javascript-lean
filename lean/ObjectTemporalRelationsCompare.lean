import ObjectTemporalRelationsFields

/-!
Compare and equals consume the same ISO fields. Only equality tests
the fixed zone identity, distinguishing UTC from a numeric zero offset.
All calendar-bearing inputs to this core have the ISO calendar.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Relations
open Values (Number Text)

open ISO.Bounds (Stamp)
open ZoneString (Zone)

def zone (a : Stamp) : Option Zone :=
  match a.payload with
  | .zonedUTC _ => some a.zone
  | _ => none

def matchesSlots (a b : Stamp) := a.payload = b.payload ∧ zone a = zone b

def order (a b : Stamp) := compareFields (fields a.payload) (fields b.payload)

def same (a b : Stamp) (n : Int) : Bool := decide (n = 0) && decide (zone a = zone b)

structure Result (a b : Stamp) (n : Int) : Prop where
  rule : Compared (fields a.payload) (fields b.payload) n
  reversed : order b a = some (-n)
  zero : n = 0 ↔ a.payload = b.payload
  equals : same a b n = true ↔ matchesSlots a b

theorem result {a b : Stamp} {n : Int} (family : a.payload.family = b.payload.family)
    (ok : a.payload.family ≠ .duration) (hit : order a b = some n) : Result a b n := by
  have rule := compared hit
  have zero : n = 0 ↔ a.payload = b.payload :=
    rule.zero.trans ⟨faithful family ok,congrArg fields⟩
  refine ⟨rule,rule.reverse.result,zero,?_⟩
  rw [same,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,zero,matchesSlots]

theorem sameInstant (x : Int) (z u : Zone) :
    order ⟨.zonedUTC x,z,none⟩ ⟨.zonedUTC x,u,none⟩ = some 0 :=
  zero_iff.mpr rfl

theorem sameZoned (x : Int) (z u : Zone) :
    same ⟨.zonedUTC x,z,none⟩ ⟨.zonedUTC x,u,none⟩ 0 = true ↔ z = u := by
  have proof := result (a := ⟨.zonedUTC x,z,none⟩) (b := ⟨.zonedUTC x,u,none⟩) rfl (by intro h; cases h) (sameInstant x z u)
  rw [proof.equals]
  exact ⟨fun h => Option.some.inj h.2,fun h => ⟨rfl,congrArg some h⟩⟩

theorem referenceDay (y : Int) (m : Nat) (p q : Nat) (less : p < q) :
    order ⟨.yearMonth ⟨y,m,p⟩,none,none⟩ ⟨.yearMonth ⟨y,m,q⟩,none,none⟩ = some (-1) :=
  Compared.result (.next (.next (.less (Int.ofNat_lt.mpr less))))

end JsProof.Objects.Temporal.Relations
