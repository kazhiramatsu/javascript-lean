import FlowTemporalWorld

/-!
A value-only lookup at any finite depth. Requiring normal return with a
TypeError callback excludes getters that would invoke user code. This is
equivalent to the callback-independent reads used by Temporal scripts,
including inherited data and absent properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWorld
open Objects Objects.Temporal
open IntrinsicOwn (Reads)
open GeneratorMeta (V)
open Flow (Runs)
open GeneratorMeta (key)

variable {S : Type} {sys : Machine S} {w t : World S} {h u : Heap S}
  {i : ObjectId} {k : Key} {v : V} {d : Option Descriptor} {fuel : Nat}

def refuse : Calls S := fun _ _ _ h => (.typeError,h)

theorem read_any (read : Objects.Read refuse h (.object i) d (.normal v,u)) :
    u = h ∧ ∀ call, Objects.Read call h (.object i) d (.normal v,h) := by
  cases read with
  | absent => exact ⟨rfl,fun _ => .absent⟩
  | data => exact ⟨rfl,fun _ => .data⟩
  | missing => exact ⟨rfl,fun _ => .missing⟩

def lookup (fuel : Nat) (i : ObjectId) (k : Key) : Code S V :=
  .action (fun w => do
    let (.normal v,h) ← Objects.get refuse w.heap i k (.object i) fuel | none
    return (v,{w with heap := h})) "expected an own Temporal slot"

def ReadsAt (fuel : Nat) (w : World S) (i : ObjectId) (k : Key) (v : V) : Prop :=
  ∀ call, Get call w.heap i k (.object i) fuel (.normal v,w.heap)

theorem lookup_iff : Runs sys (lookup fuel i k) w v t ↔ ReadsAt fuel w i k v ∧ w = t := by
  rw [lookup,Runs.action_iff]
  constructor
  · intro ok
    cases hit : Objects.get refuse w.heap i k (.object i) fuel with
    | none => rw [hit] at ok; cases ok
    | some pair =>
      rw [hit] at ok
      obtain ⟨out,h⟩ := pair
      cases out with
      | typeError | throwValue => cases ok
      | normal value =>
        obtain ⟨_,search,read⟩ := get_iff.mpr hit
        obtain ⟨rfl,all⟩ := read_any read
        cases ok
        exact ⟨fun call => ⟨_,search,all call⟩,rfl⟩
  · rintro ⟨read,rfl⟩
    rw [get_iff.mp (read refuse)]
    rfl

def checkAt (fuel : Nat) (i : ObjectId) (k : Key) (v : V) : Code S Unit :=
  (lookup fuel i k).bind fun got => ensure (decide (got = v))

theorem checkAt_iff :
    Runs sys (checkAt fuel i k v) w () t ↔ ReadsAt fuel w i k v ∧ w = t := by
  rw [checkAt,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,hit,seen⟩
    obtain ⟨read,rfl⟩ := lookup_iff.mp hit
    obtain ⟨eq,rfl⟩ := ensure_iff.mp seen
    cases of_decide_eq_true eq
    exact ⟨read,rfl⟩
  · rintro ⟨read,rfl⟩
    exact ⟨_,_,lookup_iff.mpr ⟨read,rfl⟩,ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩

theorem load_iff : Runs sys (load i k) w v t ↔ Reads w.heap i k v ∧ w = t :=
  lookup_iff (fuel := 1)

theorem checked_iff : Runs sys (slot i k v) w () t ↔ Reads w.heap i k v ∧ w = t :=
  checkAt_iff (fuel := 1)

end JsProof.Test262.TemporalWorld
