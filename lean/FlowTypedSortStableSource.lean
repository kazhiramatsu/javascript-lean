import FlowArrayFromTarget
import FlowTypedCtorNewData
import Test262TypedSortStable

/-! The index mapper cannot observe the destination. This profile projects
the writes onto an ordered log. Check that the original nodes do not
change and realize the log separately as a dense array with actual Get. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortStableComposition
open Flow.Linear (Code effect machine fetch sequence require)
open Flow (Runs)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedSortStable
open TypedSortStable.SourceArray (ascending descending)
open DataViewFlow (Trace)
variable {n : Nat} {xs ys : List Nat} {e : Element} {f : Factory} {le : Bool}

open TypedSortStable.SourceArray
open Flow.FromPlan (Port Models Execution)
open Objects (Heap)

def writer : Port Log where
  length := Flow.FromPlan.lengthOf hooks
  construct c size :=
    match c,size with
    | .object 2,some _ => .done (.normal 4)
    | _,_ => .blocked "unsupported construction"
  define i k v := require (i = 4) <| .read fun h =>
    .write {h with extra := (k,v)::h.extra} (.done (.normal ()))
  finish i _ := require (i = 4) (.done (.normal ()))

theorem models : Models writer ops := by
  constructor
  · exact Flow.FromPlan.length_effect hooks
  · intro c size h
    cases c with
    | object i =>
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i => cases i <;> cases size <;> rfl
    | _ => rfl
  · intro i k v h
    dsimp only [writer,ops,require]
    by_cases ok : i = 4
    · rw [ite_eq_left ok,ite_eq_left ok]; rfl
    · rw [ite_eq_right ok,ite_eq_right ok]; rfl
  · intro i k h
    dsimp only [writer,ops,require]
    by_cases ok : i = 4
    · rw [ite_eq_left ok,ite_eq_left ok]; rfl
    · rw [ite_eq_right ok,ite_eq_right ok]; rfl

def Source (n : Nat) :=
  Execution writer ctx ops (state n 0) .start (complete n) ∧
  (complete n).heap.extra.reverse = (ascending n).map emit ∧
  Trace (TypedCtorNewComposition.array ((ascending n).map cell)) () () ()

theorem generated_iff : Source n ↔ Generated n := by
  rw [Source,Flow.FromPlan.execution_iff models,TypedCtorNewComposition.array_iff]
  rfl

theorem projected {out : Objects.Iteration.ArrayFrom.End Log} (valid : Source n)
    (other : Execution writer ctx ops (state n 0) .start out) :
    out.heap.nodes = (state n 0).nodes ∧ out.heap.extra.reverse = (ascending n).map emit ∧
    out.status = .normal (.object 4) := by
  rw [Flow.FromPlan.unique models other valid.1]
  exact ⟨rfl,valid.2.1,rfl⟩

theorem no_extra_write {out : Objects.Iteration.ArrayFrom.End Log} (valid : Source n)
    (changed : out.heap.nodes ≠ (state n 0).nodes) :
    ¬ Execution writer ctx ops (state n 0) .start out :=
  fun run => changed (projected valid run).1

end JsProof.Test262.TypedSortStableComposition
