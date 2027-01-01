import FlowTemporalLookup
import Test262TemporalTypesTrace

/-!
The relational field rule requires exact representation of an integer.
The source checker uses a sufficient bound, but the semantic plan tests
the actual finite units. A range failure differs from an unknown conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFields
open Objects Objects.Temporal TemporalWorld
open TemporalTypes (Part Bag Access Stage Result Atom Seen convert converted)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t : World S} {i : ObjectId}
  {xs : Bag} {ks more : List Part} {k : Part} {a : Option Atom} {stage : Stage}

def exactInt (z : Int) : Bool :=
  decide ((Values.Number.ofInt z).finiteUnits = some (decide (z < 0),z.natAbs * 2^1074))

theorem integer_iff {z : Int} : exactInt z = true ↔
    (TemporalConstruct.Literal.integer z).Exact := by
  rw [exactInt,decide_eq_true_eq,TemporalConstruct.Literal.Exact]

def conversion (k : Part) : Option Atom → Option Stage
  | some (.int z) =>
    if TemporalTypes.numberKey k && exactInt z then
      if (k = .day ∨ k = .month) ∧ z ≤ 0 then some .range else some .proceed
    else none
  | none => convert k none
  | some .inf => convert k (some .inf)
  | some (.text x) => convert k (some (.text x))

theorem sound (ok : conversion k a = some stage) : TemporalTypes.Result k a stage := by
  cases a with
  | none => exact converted (k := k) (v := none) ok
  | some a =>
    cases a with
    | inf => exact converted (k := k) (v := some .inf) ok
    | text x => exact converted (k := k) (v := some (.text x)) ok
    | int z =>
      rw [conversion] at ok
      split at ok
      · next both =>
        obtain ⟨number,precise⟩ := Bool.and_eq_true_iff.mp both
        split at ok
        · next bad => cases ok; exact .negative (integer_iff.mp precise) bad.1 bad.2
        · cases ok; exact .exactInt number (integer_iff.mp precise) (by assumption)
      · cases ok

theorem complete (h : TemporalTypes.Result k a stage) : conversion k a = some stage := by
  cases h with
  | absent => rfl
  | exactInt number precise positive =>
    rw [conversion,number,integer_iff.mpr precise,ite_eq_left (show (true && true) = true from rfl)]
    exact ite_eq_right positive
  | negative precise key sign =>
    have number : TemporalTypes.numberKey k = true := by
      rcases key with rfl | rfl <;> rfl
    rw [conversion,number,integer_iff.mpr precise,ite_eq_left (show (true && true) = true from rfl)]
    exact ite_eq_left ⟨key,sign⟩
  | infinity eq => rw [conversion,convert]; exact ite_eq_left eq
  | zero eq => rw [conversion,convert]; exact ite_eq_left (.inr (.inr (.inr (.inr ⟨eq,rfl⟩))))
  | zone eq => rw [conversion,convert]; exact ite_eq_left (.inl ⟨eq,rfl⟩)
  | gregory eq => rw [conversion,convert]; exact ite_eq_left (.inr (.inr (.inl ⟨eq,rfl⟩)))
  | ad eq => rw [conversion,convert]; exact ite_eq_left (.inr (.inr (.inr (.inl ⟨eq,rfl⟩))))
  | month eq valid => rw [conversion,convert]; exact ite_eq_left (.inr (.inl ⟨eq,valid⟩))

theorem conversion_iff : conversion k a = some stage ↔ TemporalTypes.Result k a stage := ⟨sound,complete⟩

theorem accepts_checked (ok : convert k a = some stage) :
    conversion k a = some stage := complete (converted ok)

end JsProof.Test262.TemporalFields
