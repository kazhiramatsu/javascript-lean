import FlowResizeAtDirect

/-! Compare both callback state fields and the entire property heap
at each call boundary. ArrayBuffer.resize returns an exact block via
its transition rule, without requiring equality on functions. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAt
open IteratorResizeCallback (Memory concrete)
open IteratorResize (Buffer Region Image owner)
open IteratorSearch (Edit argument start closure update inert)
open Flow.Linear (Code machine effect require require_iff fetch isolate)
open Flow (Runs)
open Flow.Effect (Implements)
open GeneratorMeta (V)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Offset truncate)
open Objects.Assign (lengthKey indexKey)
open Values (Datum Number)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {s : Buffer} {r : Region} {b : Block}
  {h t : Memory} {i n : Nat} {v : V} {x : Number}
open IteratorAt (Context plain Shrink)
open IteratorRegrow (Views)
open IteratorResizeCallback (cells normalize emitted)
open TypedArrayResize (format)
open Objects.TypedArrays.Relative (CheckedAt)
open Objects.ArrayRange (index)
variable {a : Context} {vs : Views} {c : Shrink} {result : Objects.Completion V}
open TypedArrayFactoryComposition (required followed)
open TypedCtorNewComposition (expect expect_iff)
open TypedResizeComposition (adjust adjust_iff snapshot snapshot_iff)

def requireHeap (h t : Memory) : Code Unit Unit :=
  expect (h.nodes = t.nodes ∧ h.extra.resized = t.extra.resized ∧ h.extra.logRev = t.extra.logRev)

theorem heap_iff : Trace (requireHeap h t) () () () ↔ h = t := by
  rw [requireHeap,expect_iff]
  obtain ⟨hn,hr,hl⟩ := h
  obtain ⟨tn,tr,tl⟩ := t
  constructor
  · rintro ⟨rfl,rfl,rfl⟩;rfl
  · intro eq;cases eq;exact ⟨rfl,rfl,rfl⟩

def recorded (h : Memory) (cmd : Code Memory (Objects.Completion V))
    (out : Objects.Completion V) (t : Memory) : Code Unit Unit :=
  (isolate h cmd).bind fun z => require (z.1 = out) (requireHeap z.2 t)

theorem recorded_iff {cmd : Code Memory (Objects.Completion V)} :
    Trace (recorded h cmd result t) () () () ↔ Trace cmd h result t := by
  rw [recorded,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨⟨v,u⟩,⟨⟩,ran,more⟩
    obtain ⟨rfl,checked⟩ := require_iff.mp more
    cases heap_iff.mp (Flow.VM.execution_iff.mpr checked)
    exact Flow.VM.execution_iff.mpr (Flow.Linear.isolate_iff.mp ran).1
  · intro ok
    exact ⟨(result,t),(),Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp ok,rfl⟩,
      require_iff.mpr ⟨rfl,Flow.VM.execution_iff.mp (heap_iff.mpr rfl)⟩⟩

def resize (b : Block) (n : Nat) : Code Unit Unit :=
  match Objects.DataViews.toIndex (.ofNat n) with
  | .error _ => .blocked "invalid byte length"
  | .ok k => require (k = n) <|
    (isolate b (adjust 0 k true)).bind fun r => expect (r.1 = true)

theorem resize_iff : Trace (resize b n) () () () ↔
    Objects.DataViews.toIndex (.ofNat n) = .ok n ∧
    Objects.Resizable.Resize 0 b n true (true,Objects.Resizable.resized 0 b n) := by
  rw [resize]
  cases Objects.DataViews.toIndex (.ofNat n) with
  | error => exact ⟨(fun h => by cases Flow.VM.execution_iff.mp h),fun h => nomatch h.1⟩
  | ok k =>
    rw [required,Trace,Flow.VM.execution_iff,Runs.bind_iff]
    constructor
    · rintro ⟨rfl,⟨done,after⟩,⟨⟩,step,valid⟩
      have ok : done = true := expect_iff.mp (Flow.VM.execution_iff.mpr valid)
      cases ok
      have moved := adjust_iff.mp (Flow.VM.execution_iff.mpr (Flow.Linear.isolate_iff.mp step).1)
      cases moved with
      | transferred within => exact ⟨rfl,.transferred within⟩
    · rintro ⟨eq,step⟩
      cases eq
      exact ⟨rfl,(true,_),(),Flow.Linear.isolate_iff.mpr
        ⟨Flow.VM.execution_iff.mp (adjust_iff.mpr step),rfl⟩,
        Flow.VM.execution_iff.mp (expect_iff.mpr rfl)⟩

end JsProof.Test262.ResizeAt
