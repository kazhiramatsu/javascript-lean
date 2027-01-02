import FlowTypedTransformCall

/-! Filter commits no destination writes during the scan. Each
predicate observes the current cell, then its truth value determines
whether to retain the original input. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTransformComposition
open TypedTransform
open GeneratorMeta (V flag)
open Values (Datum)
open TypedArrayStates (Layout target targetId callbackId)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes History)
open ByteConversions (Column)
open TypedSpeciesDefault (fresh)
open Flow.Linear (Code effect require require_iff ask ask_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {q : Trial} {b : TypedTransform.Body} {xs ys : Column}
  {e : Element} {le : Bool} {f : Factory} {mem : Bytes} {l : Layout} {n : Nat}
  {a : Snapshot} {x y : Datum} {v : V} {i : Nat} {s t : Objects.DataViews.History} {w : Witness}
  {mapped : Bool} {area : Area} {p : TypedTransform.Program}
open Objects.ArrayCallback (truth)

def filter (a : Snapshot) (b : TypedTransform.Body) : Nat → Column → Code Unit Column
  | _,[] => .done []
  | i,x::xs =>
    (call a false b i x).bind fun answer =>
      let keep := truth answer
      (filter a b (i+1) xs).bind fun ys => .done (if keep then x::ys else ys)

theorem filter_iff : Trace (filter a b i xs) () ys () ↔ Filtered a b i xs ys := by
  rw [Trace,Flow.VM.execution_iff]
  constructor
  · induction xs generalizing i ys with
    | nil =>
      intro run; cases run; exact .done
    | cons x xs ih =>
      intro run
      rw [filter,Runs.bind_iff] at run
      obtain ⟨v,⟨⟩,one,more⟩ := run
      obtain ⟨tail,⟨⟩,rest,done⟩ := Runs.bind_iff.mp more
      have used := call_iff.mp (Flow.VM.execution_iff.mpr one)
      cases hit : truth v <;> rw [hit] at done
      · cases done; exact .skip used hit (ih rest)
      · cases done; exact .keep used hit (ih rest)
  · intro path
    induction path with
    | done => exact .done
    | keep called yes _ ih =>
      rw [filter,Runs.bind_iff]
      exact ⟨_,(),Flow.VM.execution_iff.mp (call_iff.mpr called),
        Runs.bind_iff.mpr ⟨_,(),ih,by rw [yes]; exact .done⟩⟩
    | skip called no _ ih =>
      rw [filter,Runs.bind_iff]
      exact ⟨_,(),Flow.VM.execution_iff.mp (call_iff.mpr called),
        Runs.bind_iff.mpr ⟨_,(),ih,by rw [no]; exact .done⟩⟩

end JsProof.Test262.TypedTransformComposition
