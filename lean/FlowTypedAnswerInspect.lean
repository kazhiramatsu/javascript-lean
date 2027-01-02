import FlowTypedAnswerOpen
import FlowTypedArrayVisitsChecks
import FlowTypedCtorNewImage

/-! Verify the return value and optional counter independently.
Each logged slot is checked against the same physical image. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswerComposition
open TypedAnswer
open TypedArrayStates (Layout target targetId callbackId)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.ArrayCallback (Trail)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open ByteConversions (Column)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {t : Trial} {xs : Column} {out : Trail Nat} {a : Snapshot}
  {e : Element} {le : Bool} {f : Factory} {mem : Bytes} {l : Layout} {n : Nat}
  {b : TypedAnswer.Batch} {k : Family}
open DataViewFlow (Trace)
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (required followed)

def count (n : Nat) : Option Nat → Code Unit Unit
  | none => .done ()
  | some k => expect (n = k)

theorem count_iff {test : Option Nat} :
    Trace (count n test) () () () ↔ ∀ k, test = some k → n = k := by
  cases test with
  | none => exact ⟨fun _ _ eq => (by cases eq),fun _ => .refl⟩
  | some k =>
    rw [count,expect_iff]
    exact ⟨fun eq _ h => (Option.some.inj h) ▸ eq,fun all => all k rfl⟩

def slot (a : Snapshot) (n : Nat) (ev : Objects.ArrayCallback.Event) : Code Unit Unit :=
  require (ev.index < n) (expect (ev.slot = .normal (some (a.value ev.index))))

def inspect (t : Trial) (xs : Column) (a : Snapshot) (z : Trail Nat) : Code Unit Unit :=
  require (t.method.allocation xs.length = none) <|
  require (t.method.folds = true ∨ t.extra = none) <|
  require (z.events.length ≤ xs.length) <|
    (Flow.Series.compile (slot a xs.length) z.events).bind fun _ =>
      require (z.result = .normal t.expected) (count z.heap.extra t.count)

theorem inspect_iff : Trace (inspect t xs a out) () () () ↔
    t.method.allocation xs.length = none ∧ (t.method.folds = true ∨ t.extra = none) ∧
    out.events.length ≤ xs.length ∧
    (∀ ev ∈ out.events, ev.index < xs.length ∧ ev.slot = .normal (some (a.value ev.index))) ∧
    out.result = .normal t.expected ∧ (∀ k, t.count = some k → out.heap.extra = k) := by
  rw [inspect,required,required,required,followed,TypedArrayVisits.each,required,count_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr
    (forall_congr' fun _ => forall_congr' fun _ => by rw [slot,required,expect_iff]) Iff.rfl)))

end JsProof.Test262.TypedAnswerComposition
