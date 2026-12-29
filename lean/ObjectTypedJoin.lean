import ObjectOutcomeTrace
import ObjectTypedArray
import ObjectArrayJoinTrace

/-!
ECMA-262 (2025) §23.2.3.18. A typed receiver snapshots its internal
length before separator conversion. Only the element loop is shared with
Array.prototype.join. Typed reads produce numeric values or undefined,
so ArrayJoin.element's null branch is unreachable for these instances.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Join
open Values

open ArrayJoin (Ops Plan delimiter Visits scan)
open Outcome (after Follows after_iff)

variable {S : Type}

def run (ops : Ops S) (w : Witness) (h : Heap S) (separator : Value) : Option (Outcome S Text) :=
  match w.length with
  | none => some (.typeError,h)
  | some n => after (delimiter ops h separator) fun sep t =>
    scan ops ⟨w.id,n,sep⟩ t 0 [] n

inductive Joined (ops : Ops S) (w : Witness) (h : Heap S) (separator : Value) :
    Outcome S Text → Prop where
  | invalid : w.length = none → Joined ops w h separator (.typeError,h)
  | live : w.length = some n →
      Follows (fun out => delimiter ops h separator = some out)
        (fun sep t out => ∃ work, Visits ops ⟨w.id,n,sep⟩ t 0 [] out work) out →
      Joined ops w h separator out

variable {ops : Ops S} {w : Witness} {h t : Heap S} {v e : Value} {n : Nat}
  {out other : Outcome S Text} {sep s : Text}

theorem ready (valid : w.length = some n) :
    run ops w h v = some out ↔
      Follows (fun r => delimiter ops h v = some r)
        (fun units u r => ∃ work, Visits ops ⟨w.id,n,units⟩ u 0 [] r work) out := by
  rw [run,valid]
  refine after_iff (fun _ => Iff.rfl) ?_
  intro units u
  rw [ArrayJoin.scan_iff]
  exact ⟨fun ⟨work,seen,_⟩ => ⟨work,seen⟩,fun ⟨work,seen⟩ => ⟨work,seen,seen.bound⟩⟩

theorem joined_iff : run ops w h v = some out ↔ Joined ops w h v out := by
  constructor
  · intro ok
    cases size : w.length with
    | none => rw [run,size] at ok;cases ok;exact .invalid size
    | some n => exact .live size ((ready size).mp ok)
  · intro done
    cases done with
    | invalid size => rw [run,size]
    | live size done => exact (ready size).mpr done

theorem deterministic (a : Joined ops w h v out) (b : Joined ops w h v other) : out = other :=
  Option.some.inj ((joined_iff.mpr a).symm.trans (joined_iff.mpr b))

theorem abrupt (valid : w.length = some n) (bad : delimiter ops h v = some (.throwValue e,t)) :
    Joined ops w h v (.throwValue e,t) := by
  apply joined_iff.mp
  rw [run,valid]
  dsimp only [after]
  rw [bad]
  rfl

theorem type_error (valid : w.length = some n) (bad : delimiter ops h v = some (.typeError,t)) :
    Joined ops w h v (.typeError,t) := by
  apply joined_iff.mp
  rw [run,valid]
  dsimp only [after]
  rw [bad]
  rfl

theorem empty (size : w.length = some 0)
    (converted : delimiter ops h v = some (.normal sep,t)) :
    Joined ops w h v (.normal [],t) :=
  .live size (.normal converted ⟨0,.done (Nat.not_lt_zero _)⟩)

theorem normal (valid : w.length = some n) (done : Joined ops w h v (.normal s,t)) :
    ∃ sep u, delimiter ops h v = some (.normal sep,u) ∧
      Visits ops ⟨w.id,n,sep⟩ u 0 [] (.normal s,t) n := by
  have effect := (ready valid).mp (joined_iff.mpr done)
  cases effect with
  | normal converted visits =>
    obtain ⟨work,seen⟩ := visits
    have same : work = n := ArrayJoin.normal_count seen
    subst work
    exact ⟨_,_,converted,seen⟩

end JsProof.Objects.TypedArrays.Join
