import FlowTypedRangeFile
import FlowTypedStorageReplay
import FlowTypedSetStoreHistory
import Test262TypedRangeFill

/-! Coerce the supplied value once. The VM then produces exactly
one indexed edit per location, in ascending index order, and replays
all concrete stores for either endian mode. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeFillComposition
open TypedRangeFill
open Objects (Heap)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Ranges (Ops Request)
open TypedArrayFamily (Family Factory Features)
open TypedSetGate (isBig)
open Flow.Linear (Code effect sequence fetch require)
open Flow.TypedRanges (Port Models Command prepare prepare_iff)
open GeneratorMeta (V str)
open Values (Datum)
open DataViewFlow (Trace)
open TypedRangeComposition (member member_iff Linked Rows rows_iff normal normal_iff present present_iff)
open TypedSetGate (layout)
open TypedSetTables (view)
open TypedRange (filler start)
open ByteConversions (Column)
open TypedSetStore (Edits)
variable {p : TypedRangeFill.Program} {e : Element} {f : Factory} {r : Row} {k : Family}
  {i j n : Nat} {log : Objects.DataViews.History} {x : Datum} {w : Witness}
  {xs ys : Column} {es : Edits} {le : Bool}
open TypedCtorNewComposition (expect expect_iff)
open TypedSetStoreComposition (replay replay_iff)
open TypedStorage (ReadAll all_iff)

def schedule (x : Datum) (first : Nat) : Nat → Code Unit Edits
  | 0 => .done []
  | n+1 => (schedule x first n).bind fun prior => .done (⟨first+n,x,x⟩::prior)

theorem scheduled : Trace (schedule x i n) () es () ↔ Written x i n es := by
  induction n generalizing es with
  | zero =>
    rw [schedule,Trace,Flow.VM.execution_iff]
    constructor <;> intro ok <;> cases ok
    · exact .empty
    · exact .done
  | succ n ih =>
    rw [schedule,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨_,⟨⟩,prior,next⟩
      cases next
      exact .more (ih.mp (Flow.VM.execution_iff.mpr prior))
    · intro ok
      cases ok with
      | more prev => exact ⟨_,(),Flow.VM.execution_iff.mp (ih.mpr prev),.done⟩

theorem exact_edits (ok : Trace (schedule x i n) () es ()) : edits x i n = es :=
  (Prod.mk.inj (Option.some.inj
    ((Flow.Linear.trace_iff.mp (scheduled.mpr (written x i n))).symm.trans
      (Flow.Linear.trace_iff.mp ok)))).1

def applyFill (w : Witness) (le : Bool) (xs : Column) (x : Datum) (i j : Nat) :
    Code Objects.DataViews.History Unit :=
  (Flow.Linear.isolate () (schedule x i (j-i))).bind fun out =>
    replay w le xs out.1

theorem applied_iff :
    Trace (applyFill w le xs x i j) [] () log ↔
      TypedSetStore.Applied w le xs (edits x i (j-i)) log := by
  rw [applyFill,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨es,⟨⟩⟩,_,made,finished⟩
    obtain ⟨ran,rfl⟩ := Flow.Linear.isolate_iff.mp made
    cases exact_edits (Flow.VM.execution_iff.mpr ran)
    exact replay_iff.mp (Flow.VM.execution_iff.mpr finished)
  · intro ok
    exact ⟨(edits x i (j-i),()),[],Flow.Linear.isolate_iff.mpr
      ⟨Flow.VM.execution_iff.mp (scheduled.mpr (written ..)),rfl⟩,
      Flow.VM.execution_iff.mp (replay_iff.mpr ok)⟩

def Proven (w : Witness) (xs ys : Column) (x : Datum) (i j : Nat) :=
  ∀ le, ∃ log, Trace (applyFill w le xs x i j) [] () log ∧
    Trace (expect (w.length = some ys.length)) () () () ∧ ReadAll w le log ys

theorem answer_iff : Proven w xs ys x i j ↔ Answer w xs ys x i j := by
  constructor
  · intro all
    refine ⟨written ..,?_⟩
    intro le
    obtain ⟨log,wrote,size,seen⟩ := all le
    exact ⟨log,applied_iff.mp wrote,expect_iff.mp size,all_iff.mp seen⟩
  · intro ok le
    obtain ⟨log,wrote,size,seen⟩ := ok.2 le
    exact ⟨log,applied_iff.mpr wrote,expect_iff.mpr size,all_iff.mpr seen⟩

end JsProof.Test262.TypedRangeFillComposition
