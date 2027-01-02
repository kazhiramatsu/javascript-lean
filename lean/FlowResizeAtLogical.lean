import FlowResizeAtAccess
import FlowTypedRABHelper
import FlowTypedRABSequenceBatch

/-! Convert the relative index to the selected logical cell. Borrowed
methods use length zero for an invalid view. A direct method cannot
start this path unless its entry length is present. -/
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
open IteratorAt (observed)
open TypedArrayFactoryComposition (required)

def Helpers (e : Element) :=
  ∀ derived n, Trace (ResizeAccess.convert e derived n) () (emitted (format e).big n) ()

theorem helpers_iff : Helpers e ↔
    ∀ derived n, IteratorLocate.helper e derived n = some (emitted (format e).big n) :=
  ⟨fun run d k => ResizeAccess.convert_iff.mp (run d k),
    fun ok d k => ResizeAccess.convert_iff.mpr (ok d k)⟩

def logical (r : Region) (s : Buffer) (x : Number) (wanted : Datum) : Code Unit Unit :=
  .read fun _ => match index (cells r s) (truncate x) with
    | none => require (Datum.undef = wanted) (.done ())
    | some k => .read fun _ =>
      require (Datum.number (.ofNat (s.cell (r.offset+k))) = wanted) (.done ())

theorem logical_iff {wanted : Datum} :
    Trace (logical r s x wanted) () () () ↔ observed r s x = wanted := by
  rw [Trace,Flow.VM.execution_iff,logical,Runs.read_iff,observed]
  cases index (cells r s) (truncate x) with
  | none => exact ⟨fun a => (require_iff.mp a).1,fun h => require_iff.mpr ⟨h,.done⟩⟩
  | some => exact ⟨fun a => (require_iff.mp (Runs.read_iff.mp a)).1,
      fun h => .read (require_iff.mpr ⟨h,.done⟩)⟩

abbrev root := IteratorSearch.start

theorem borrowed_result (image : Image e le s b)
    (ran : Trace (borrowed (plain r e le b) (.primitive (.number x))) root (.normal v) root) :
    normalize v = some (observed r s x) := by
  let ctx := plain r e le b
  have len : ctx.size root = cells r s := IteratorResizeCallback.length_read image r
  have bound := Nat.le_trans (IteratorLocate.bound r s) image.bound
  have known := borrowed_iff.mpr (IteratorAt.rechecked len bound (IteratorSearch.numeric ctx.edit root x))
  have eq := (Flow.VM.execution_iff.mp ran).deterministic (Flow.VM.execution_iff.mp known)
  rw [Objects.Completion.normal.inj eq.1]
  exact IteratorAt.normalized image

theorem typed_result (image : Image e le s b)
    (ran : Trace (direct (plain r e le b) (r.record e b).length
      (.primitive (.number x))) root (.normal v) root) :
    normalize v = some (observed r s x) := by
  let ctx := plain r e le b
  have len := IteratorResize.measured (r:=r) image
  have valid : (r.record e b).length = some (cells r s) := by
    cases size : r.length s.size with
    | none =>
      rw [len,size] at ran
      cases Flow.VM.execution_iff.mp ran
    | some n => rw [len,size,cells,size];rfl
  have bound := Nat.le_trans (IteratorLocate.bound r s) image.bound
  have known := direct_iff.mpr (TypedRABAt.rechecked (a:=ctx) valid bound
    (IteratorSearch.numeric ctx.edit root x))
  have eq := (Flow.VM.execution_iff.mp ran).deterministic (Flow.VM.execution_iff.mp known)
  rw [Objects.Completion.normal.inj eq.1]
  exact IteratorAt.normalized image

end JsProof.Test262.ResizeAt
