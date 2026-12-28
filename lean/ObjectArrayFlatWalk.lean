import ObjectArrayCallbackPlan
import ObjectOutcomeTrace
import ObjectAssignPlan

/-!
ECMA-262 (2025) §23.1.3.13.1. A frame consumes a fixed count of
source indices and carries the target cursor separately. Every probe
runs against the latest heap. Holes skip the visitor entirely.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayFlat
open Values

variable {S : Type}

abbrev Output (S : Type) := Outcome S Nat
abbrev Place (S : Type) := Heap S → Nat → Nat → Value → Option (Output S)
abbrev Rule (S : Type) := Heap S → Nat → Nat → Value → Output S → Prop

def walk (base : ArraySearch.Ops S) (visit : Place S) (src : ObjectId) (h : Heap S)
    (pos i : Nat) : Nat → Option (Output S)
  | 0 => some (.normal pos,h)
  | n+1 =>
    Outcome.after (ArraySearch.probe base .indexOf h src i) fun slot t =>
      match slot with
      | none => walk base visit src t pos (i+1) n
      | some v => Outcome.after (visit t pos i v) fun j u =>
          walk base visit src u j (i+1) n

inductive Walk (base : ArraySearch.Ops S) (rule : Rule S) (src : ObjectId) :
    Heap S → Nat → Nat → Nat → Output S → Prop where
  | endOf : Walk base rule src h pos i 0 (.normal pos,h)
  | probeError : ArraySearch.probe base .indexOf h src i = some (.typeError,t) →
      Walk base rule src h pos i (n+1) (.typeError,t)
  | probeThrow : ArraySearch.probe base .indexOf h src i = some (.throwValue e,t) →
      Walk base rule src h pos i (n+1) (.throwValue e,t)
  | hole : ArraySearch.probe base .indexOf h src i = some (.normal none,t) →
      Walk base rule src t pos (i+1) n out → Walk base rule src h pos i (n+1) out
  | visitError : ArraySearch.probe base .indexOf h src i = some (.normal (some v),t) →
      rule t pos i v (.typeError,u) → Walk base rule src h pos i (n+1) (.typeError,u)
  | visitThrow : ArraySearch.probe base .indexOf h src i = some (.normal (some v),t) →
      rule t pos i v (.throwValue e,u) → Walk base rule src h pos i (n+1) (.throwValue e,u)
  | more : ArraySearch.probe base .indexOf h src i = some (.normal (some v),t) →
      rule t pos i v (.normal j,u) → Walk base rule src u j (i+1) n out →
      Walk base rule src h pos i (n+1) out

variable {base : ArraySearch.Ops S} {visit : Place S} {rule other : Rule S}
  {src i pos n : Nat} {h : Heap S} {out : Output S}

theorem walk_iff
    (applyAt : ∀ {h pos i v r}, visit h pos i v = some r ↔ rule h pos i v r) :
    walk base visit src h pos i n = some out ↔ Walk base rule src h pos i n out := by
  constructor
  · intro ok
    induction n generalizing h pos i with
    | zero => cases ok;exact .endOf
    | succ n ih =>
      rw [walk,Outcome.after] at ok
      obtain ⟨⟨status,t⟩,probed,tail⟩ := Assign.bind_some_iff.mp ok
      cases status with
      | typeError => cases tail;exact .probeError probed
      | throwValue => cases tail;exact .probeThrow probed
      | normal slot =>
        cases slot with
        | none => exact .hole probed (ih tail)
        | some v =>
          obtain ⟨⟨result,u⟩,first,rest⟩ := Assign.bind_some_iff.mp tail
          cases result with
          | typeError => cases rest;exact .visitError probed (applyAt.mp first)
          | throwValue => cases rest;exact .visitThrow probed (applyAt.mp first)
          | normal => exact .more probed (applyAt.mp first) (ih rest)
  · intro proof
    induction proof with
    | endOf => rfl
    | probeError failed | probeThrow failed => rw [walk,Outcome.after,failed];rfl
    | hole probe _ ih => rw [walk,Outcome.after,probe];exact ih
    | visitError probe failed | visitThrow probe failed =>
      rw [walk,Outcome.after,probe]
      dsimp only [Option.bind,Outcome.bind]
      rw [Outcome.after,applyAt.mpr failed];rfl
    | more probe first _ ih =>
      rw [walk,Outcome.after,probe]
      dsimp only [Option.bind,Outcome.bind]
      rw [Outcome.after,applyAt.mpr first];exact ih

theorem Walk.transport (proof : Walk base rule src h pos i n out)
    (step : ∀ {h j i v r}, rule h j i v r → other h j i v r) :
    Walk base other src h pos i n out := by
  induction proof with
  | endOf => exact .endOf
  | probeError p => exact .probeError p
  | probeThrow p => exact .probeThrow p
  | hole p _ ih => exact .hole p ih
  | visitError p q => exact .visitError p (step q)
  | visitThrow p q => exact .visitThrow p (step q)
  | more p q _ ih => exact .more p (step q) ih

theorem Walk.progress {j : Nat} {t : Heap S}
    (proof : Walk base rule src h pos i n (.normal j,t))
    (step : ∀ {t pos i v j u}, rule t pos i v (.normal j,u) → pos ≤ j) : pos ≤ j := by
  induction n generalizing h pos i with
  | zero => cases proof;exact Nat.le_refl _
  | succ n ih =>
    cases proof with
    | hole _ rest => exact ih rest
    | more _ hit rest => exact Nat.le_trans (step hit) (ih rest)

end JsProof.Objects.ArrayFlat
