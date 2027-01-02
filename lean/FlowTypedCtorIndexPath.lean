import FlowTypedCtorIndexNumeric
import FlowTypedCtorNewEnter
import FlowTypedCtorBufferBody

/-! Select a primitive length or a buffer overload. The success path of
a view must return its actual witness without detaching its backing store. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorIndexComposition
open TypedCtorIndex
open Objects.TypedArrays (Element)
open Objects.ArrayCallback.Dense (Table.atRow)
open TypedArrayStates (bufferId targetId)
open TypedArrayFamily (Factory Features address)
open Flow.Linear (Code machine expansion fetch require isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (followed required)
open TypedCtorNewComposition (executeAt executeAt_iff expect expect_iff)
variable {e : Element} {x : Values.Number} {r : Row} {p : TypedCtorIndex.Program}
  {i n : Nat} {b : Backing} {le : Bool}
open Objects.TypedArrays.Entry (Enter gate gate_iff)
open TypedCtorBuffer (Call Claim)
open TypedCtorBufferComposition (step step_iff)
open TypedCtorNewComposition (allocate allocate_iff)
variable {c : Call} {q : Claim}

def lengthOf : Except Objects.DataViews.Error Objects.TypedArrays.Entry.Path → Option Nat
  | .ok (.size n) => some n
  | _ => none

theorem lengthOf_iff {answer : Except Objects.DataViews.Error Objects.TypedArrays.Entry.Path} :
    lengthOf answer = some n ↔ answer = .ok (.size n) := by
  cases answer with
  | error => constructor <;> intro eq <;> cases eq
  | ok v => cases v <;> constructor <;> intro eq <;> cases eq <;> rfl

def count (e : Element) (x : Values.Number) (n : Nat) (le : Bool) : Code Unit Unit :=
  let len := lengthOf (gate (some (address .constructor e)) (.number x))
  (expect (len = some n)).bind fun _ =>
  allocate (.count n) e .passthrough le (.shape n false none)

theorem count_iff : Trace (count e x n le) () () () ↔
    Enter (some (address .constructor e)) (.number x) (.ok (.size n)) ∧
    ∃ mem, TypedCtorNew.Made (.count n) e .passthrough le mem ∧
      TypedCtorNew.Holds (.count n) e .passthrough le mem (.shape n false none) := by
  rw [count]
  dsimp only
  rw [followed,expect_iff,lengthOf_iff,gate_iff,allocate_iff]

def success (b : Backing) (out : TypedRegionComposition.Answer)
    (t : TypedCtorBuffer.State) : Code Unit Unit :=
  (expect (t.cap = b.initial.cap)).bind fun _ =>
  (expect (t.detached = b.initial.detached)).bind fun _ =>
  expect (out.isOk = true)

theorem success_iff {out : TypedRegionComposition.Answer} {t : TypedCtorBuffer.State} :
    Trace (success b out t) () () () ↔ t = b.initial ∧ ∃ w, out = .ok w := by
  rw [success,followed,expect_iff,followed,expect_iff,expect_iff]
  constructor
  · rintro ⟨cap,calls,ok⟩
    constructor
    · cases t
      exact congr (congrArg TypedCtorBuffer.State.mk cap) calls
    · cases out with
      | ok v => exact ⟨v,rfl⟩
      | error => cases ok
  · rintro ⟨rfl,w,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

def view (e : Element) (b : Backing) (c : Call) (q : Claim) : Code Unit Unit :=
  (isolate b.initial (step e b.storage ⟨c,q⟩)).bind fun pair => success b pair.1 pair.2

theorem view_iff : Trace (view e b c q) () () () ↔ CallSite e b c q := by
  rw [view,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨⟨out,t⟩,⟨⟩,start,stop⟩
    obtain ⟨rfl,w,rfl⟩ := success_iff.mp (Flow.VM.execution_iff.mpr stop)
    have seen := step_iff.mp (Flow.VM.execution_iff.mpr (isolate_iff.mp start).1)
    exact ⟨seen.path,w,seen.made,seen.assertion⟩
  · rintro ⟨path,w,made,post⟩
    exact ⟨(.ok w,b.initial),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp
        (step_iff.mpr ⟨path,c.converted e b.storage,made,post⟩),rfl⟩,
      Flow.VM.execution_iff.mp (success_iff.mpr ⟨rfl,w,rfl⟩)⟩

def output (e : Element) (x : Values.Number) (n : Nat) (le : Bool) : Path → Code Unit Unit
  | .count => count e x n le
  | .explicit b => view e b ⟨.number .posZero,.number x⟩ (.length n)
  | .offset b => view e b ⟨.number x,.missing⟩ (.offset (.ofNat n))

theorem output_iff {path : Path} :
    (∀ le, Trace (output e x n le path) () () ()) ↔ Output e x n path := by
  constructor
  · intro run
    cases path with
    | count => exact .count (count_iff.mp (run false)).1 (fun le => (count_iff.mp (run le)).2)
    | explicit => exact .explicit (view_iff.mp (run false))
    | offset => exact .offset (view_iff.mp (run false))
  · intro done le
    cases done with
    | count arg size => exact count_iff.mpr ⟨arg,size le⟩
    | explicit site | offset site => exact view_iff.mpr site

end JsProof.Test262.TypedCtorIndexComposition
