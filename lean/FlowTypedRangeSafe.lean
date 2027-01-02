import FlowTypedRangePrepare
import FlowTypedRangeEdition

/-! Normal copy plans expose the original end bound. Whenever the
second validation gives the original extent, the VM implements both
editions and the pinned element-by-element observation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedRanges
open Objects (Heap Outcome)
open Objects.TypedArrays
open Objects.TypedArrays.Ranges (Ops Request Commit)
open Objects.ArrayRange (Copy)
open Objects.ArrayEdit (relative)
open Objects.ArraySearch (truncate)
open Linear (Code effect sequence continue_eq)
open Values (Number Datum)
open Test262.TypedPrimitiveComposition (after after_effect)
open Objects.DataViews (Bytes)
open Objects.ArrayEdit (relative_le)
variable {S : Type} {port : Port S} {ops : Ops S} {h t : Heap S}
  {n m d i j : Nat} {v : Objects.Value} {q : Request} {c : Copy}

theorem limit_of_end (ok : Ranges.endAt ops n h v = some (.normal i,t)) : i ≤ n := by
  have mapped (w : Objects.Value)
      (eq : (ops.number h w).map (Outcome.map (index n)) = some (.normal i,t)) : i ≤ n := by
    cases num : ops.number h w with
    | none => rw [num] at eq; cases eq
    | some pair =>
      rw [num] at eq
      rcases pair with ⟨r,t⟩
      cases r with
      | normal x => cases eq; exact relative_le n (truncate x)
      | _ => cases eq
  cases v with
  | primitive d =>
    cases d with
    | undef => cases ok; exact Nat.le_refl _
    | _ => exact mapped (.primitive _) ok
  | symbol i => exact mapped (.symbol i) ok
  | object i => exact mapped (.object i) ok

theorem issued (ok : Ranges.revisit ops n d i j h = some (.normal (.copyWithin c m),t)) :
    c = Copy.make n d i j := by
  unfold Ranges.revisit at ok
  dsimp only at ok
  split at ok
  · cases ok; rfl
  · rw [Ranges.checked] at ok; split at ok <;> cases ok; rfl

theorem bounded (len : ops.check h = some n)
    (ok : Ranges.Runs ops h q (.normal (.copyWithin c m),t)) :
    Ranges.live c n = c.count := by
  cases ok with
  | valid entry steps =>
    cases Option.some.inj (entry.symm.trans len)
    cases q with
    | copyWithin x a b =>
      rw [Ranges.Converts] at steps
      cases steps with
      | normal _ second =>
        cases second with
        | normal _ last =>
          cases last with
          | normal got done =>
            rw [issued done]
            exact Ranges.unclipped (limit_of_end got)
    | fill x a b =>
      rw [Ranges.Converts] at steps
      cases steps with
      | normal _ second =>
        cases second with
        | normal _ last =>
          cases last with
          | normal _ done =>
            unfold Ranges.checked at done
            dsimp only at done
            split at done <;> cases done

theorem both_editions (m : Models port ops) (len : ops.check h = some n)
    (ok : VM.Trace Linear.expansion (VM.start (prepare port q) h)
      (VM.start (.done (.normal (.copyWithin c n))) t))
    (v : View) (bytes : Bytes) :
    Moves (walk25 v c n) bytes (Ranges.copy v c n bytes) ∧
    Moves (walk26 v c n) bytes (Ranges.copy v c n bytes) := by
  have full := bounded len ((prepare_iff m).mp ok)
  exact ⟨walk25_iff.mpr (Ranges.full25 full),walk26_iff.mpr (Ranges.sameDirection _ _ _ _ full)⟩

end JsProof.Flow.TypedRanges
