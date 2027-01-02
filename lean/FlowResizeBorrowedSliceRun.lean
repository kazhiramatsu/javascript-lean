import FlowResizeBorrowedSliceHooks
import Test262IteratorResizeSliceReadback

/-! Measure once before coercion. In either slice profile the result
comes from a complete plan including every HasProperty, optional Get,
array creation and final length write. The proof of existence here
ranges over all finite budgets, as in the original relation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.BorrowedSlice
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open IteratorResizeCallback (Memory)
open IteratorResize (Buffer Region Image owner extent span)
open GeneratorMeta (V num)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.Assign (lengthKey indexKey)
open TypedArrayResize (format)
open Flow.Linear (effect fetch require isolate)
open Values (Datum)
variable {a : Slice} {big le : Bool} {e : Element} {s : Buffer} {h t : Memory}
  {b after : Block} {i j k n : Nat} {args : List V}
open IteratorResizeSlice (request reset)
open IteratorResizeCallback (concrete)
open Objects.Iteration
open Flow.EditSchedule (invoke invoked)
open Flow.Linear (effect_of_implements)

def Measured (a : Slice) (e : Element) (b : Block) (h : Memory) :=
  Trace ((hooks a (format e).big).get owner lengthKey) h
    (.normal (ArrayFrom.index ((a.view.record e b).length.getD 0))) h

theorem measured_iff : Measured a e b h ↔
    (a.ops (format e).big).base.get h owner lengthKey =
      some (.normal (ArrayFrom.index ((a.view.record e b).length.getD 0)),h) :=
  Flow.VM.execution_iff.trans ((lookup a (format e).big).get owner lengthKey)

def Probe (a : Slice) (e : Element) (le : Bool) (b : Block) (h : Memory) (k : Nat) :=
  Trace (Flow.IndexSearch.probe (hooks a (format e).big) .indexOf owner k) h
    (.normal (concrete a.view e le b k)) h

theorem probe_iff : Probe a e le b h k ↔
    Objects.ArrayEdit.probe (a.ops (format e).big) h owner k =
      some (.normal (concrete a.view e le b k),h) :=
  Flow.VM.execution_iff.trans (Flow.IndexSearch.probe_iff (lookup a (format e).big) .indexOf owner k)

def copy (a : Slice) (big : Bool) (args : List V) (budget : Nat) : Code Memory Nat :=
  .read fun h => .write (reset h) <|
  (invoke (methods a big) (request args) budget).bind fun status =>
    match status with
    | .normal (.object i) => .read fun t =>
        require (t.extra.resized = a.edit.isSome) (.done i)
    | _ => .blocked "slice did not return a result object"

theorem copy_iff {budget : Nat} :
    Trace (copy a big args budget) h i t ↔
      t.extra.resized = a.edit.isSome ∧
        ∃ n, Objects.ArrayUpdate.Executes (a.ops big) (reset h) (request args)
          (.normal (.object i),t) n ∧ n ≤ budget := by
  rw [Trace,Flow.VM.execution_iff,copy,Runs.read_iff,Runs.write_iff,Runs.bind_iff]
  constructor
  · rintro ⟨out,u,ran,last⟩
    cases out with
    | normal value =>
      cases value with
      | object id =>
        obtain ⟨matchEdit,done⟩ := Flow.Linear.require_iff.mp (Runs.read_iff.mp last)
        cases done
        exact ⟨matchEdit,(invoked (models a big)).mp (Flow.VM.execution_iff.mpr ran)⟩
      | _ => cases last
    | _ => cases last
  · rintro ⟨matchEdit,ran⟩
    exact ⟨.normal (.object i),t,
      Flow.VM.execution_iff.mp ((invoked (models a big)).mpr ran),
      .read (Flow.Linear.require_iff.mpr ⟨matchEdit,.done⟩)⟩

def Copied (a : Slice) (big : Bool) (h : Memory) (args : List V) (i : Nat) (t : Memory) :=
  ∃ budget, Trace (copy a big args budget) h i t

theorem copied_iff : Copied a big h args i t ↔ a.Copied big h args i t := by
  constructor
  · rintro ⟨_,done⟩
    obtain ⟨matchEdit,n,ran,_⟩ := copy_iff.mp done
    exact ⟨matchEdit,n,ran⟩
  · rintro ⟨matchEdit,n,ran⟩
    exact ⟨n,copy_iff.mpr ⟨matchEdit,n,ran,Nat.le_refl _⟩⟩

end JsProof.Test262.BorrowedSlice
