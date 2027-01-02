import FlowClassRangeRun
import FlowTypedRABCell
import Test262IteratorResizeEditInvoke

/-! Borrowed array methods dispatch through typed indexed access.
The deletion and allocation branches have no transitions in these
receivers. An absent element and an invalid key stay distinct. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeEdit
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Job Memory memory base ops)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open GeneratorMeta (V)
open Flow.Linear (Code effect machine)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {r : Region} {j : Job}
  {s t u : Buffer} {b d z : Block} {h w : Memory}
open Flow.Effect (Implements)
open Objects.ArraySearch (Offset truncate)

def cast : V → Code Memory (Objects.Completion Offset)
  | .primitive .undef => .done (.normal (.natural 0))
  | .primitive (.number x) => .done (.normal (truncate x))
  | _ => .blocked "index conversion"

def hooks (r : Region) (big : Bool) : Flow.IndexSearch.Methods Buffer Empty Empty where
  box _ := .blocked "expected object"
  get i k := (ResizeAccess.get r big i k).bind fun v => .done (.normal v)
  has i k := (ResizeAccess.has r big i k).bind fun v => .done (.normal v)
  convert := cast

theorem lookup (r : Region) (big : Bool) :
    Flow.IndexSearch.Models machine (hooks r big) (base r big) := by
  constructor
  · exact fun _ => Implements.blocked _
  · intro i k h out t
    rw [Flow.Linear.runs_iff]
    dsimp only [hooks,base]
    rw [Flow.Linear.sequence,ResizeAccess.get_eq]
    cases IteratorResizeEdit.fetch r big h i k <;> exact Iff.rfl
  · intro i k h out t
    rw [Flow.Linear.runs_iff]
    dsimp only [hooks,base]
    rw [Flow.Linear.sequence,ResizeAccess.has_eq]
    cases IteratorResizeEdit.existsAt r big h i k <;> exact Iff.rfl
  · intro v h out t
    rw [Flow.Linear.runs_iff]
    cases v with
    | object | symbol => exact Iff.rfl
    | primitive d => cases d <;> exact Iff.rfl

def methods (r : Region) (big : Bool) : Flow.RangeSchedule.Methods Buffer Empty Empty where
  edit := {
    base := hooks r big
    allocate _ _ := .blocked "unsupported allocation"
    create _ _ _ := .blocked "unsupported creation"
    put := ResizeAccess.put r big
    erase _ _ := .blocked "unsupported deletion" }
  fresh _ := .blocked "unexpected new array"
  overflow := .done .undef

theorem models (r : Region) (big : Bool) :
    Flow.RangeSchedule.Models machine (methods r big) (ops r big) := by
  constructor
  · constructor
    · exact lookup r big
    · exact fun _ _ => Implements.blocked _
    · exact fun _ _ _ => Implements.blocked _
    · intro i k v h out t
      rw [Flow.Linear.runs_iff]
      dsimp only [methods,ops]
      rw [ResizeAccess.put_eq]
    · exact fun _ _ => Implements.blocked _
  · exact fun _ => Implements.blocked _
  · intro h a t
    rw [Flow.Linear.runs_iff]
    exact Iff.rfl

end JsProof.Test262.ResizeEdit
