import FlowBufferSpeciesFile
import FlowBufferConvert
import FlowLinearQuery
import Test262BufferSlice

/-!
The left and right arguments have separate receivers and conversion
methods. The right conversion runs on the heap after the left one,
so its suffix is appended to the first recorded suffix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferSliceComposition
open Values Objects Objects.Buffers Objects.Buffers.Slice Flow.Linear BufferSlice
open BufferSpeciesComposition (Memory Bytes transfer transfer_iff projected projected_iff)
open DataViewFlow (Trace)
variable {p : BufferSlice.Program} {h t u : Slice.Store} {bytes after : Bytes}
  {s strict : Bool} {n : Nat} {w : Window} {trial : Trial} {hit : Hit} {results : Record}
  {xs ys : List Trial} {log : List Hit}


def methods (a : Args) : Flow.Coercion.Methods Text Empty Empty :=
  Flow.Coercion.methods (argumentOps a).conversion

def number (a : Args) (id : ObjectId) := BufferConversion.numeric (methods a) (argumentOps a) (.object id)

def both (a : Args) : Code (Heap Text) (Number × Number) :=
  (number a 0).bind fun
    | .normal x => (number a 1).bind fun
      | .normal y => .done (x,y)
      | _ => .blocked "right argument rejected"
    | _ => .blocked "left argument rejected"

theorem ordered (a : Args) :
    Trace (both a) basis (a.left.number,a.right.number)
      {basis with extra := a.left.suffix ++ a.right.suffix} := by
  have left : Trace (number a 0) basis (.normal a.left.number)
      {basis with extra := a.left.suffix} :=
    Flow.VM.execution_iff.mpr
      ((BufferConversion.converted (Flow.Coercion.models machine (argumentOps a).conversion)).mpr
        (coerced a).1)
  have right : Trace (number a 1) {basis with extra := a.left.suffix} (.normal a.right.number)
      {basis with extra := a.left.suffix ++ a.right.suffix} :=
    Flow.VM.execution_iff.mpr
      ((BufferConversion.converted (Flow.Coercion.models machine (argumentOps a).conversion)).mpr
        (coerced a).2)
  rw [Trace,Flow.Linear.trace_iff,both,Flow.Linear.sequence,Flow.Linear.trace_iff.mp left]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.sequence,Flow.Linear.trace_iff.mp right]
  rfl

abbrev ArgumentsOut := Number × Option Number × Text

def evaluate : Arguments → Code Unit ArgumentsOut
  | .absent => .done (.nan,none,[])
  | .start a => .done (a.getD .nan,none,[])
  | .pair a b => .done (a.getD .nan,b,[])
  | .hooks a =>
    (isolate basis (both a)).bind fun pair => .done (pair.1.1,some pair.1.2,pair.2.extra)

theorem evaluate_eq (args : Arguments) : Query.eval (evaluate args) = convertArgs args := by
  cases args with
  | hooks a =>
    rw [evaluate,Query.bind,Query.run,Flow.Linear.trace_iff.mp (ordered a),convertArgs,convert_order]
    rfl
  | _ => rfl

def prepare (n : Nat) (args : Arguments) : Code Unit (Window × Text) :=
  (evaluate args).bind fun pair =>
    let first := ArrayEdit.relative n (ArraySearch.truncate pair.1)
    let last := match pair.2.1 with
      | none => n
      | some v => ArrayEdit.relative n (ArraySearch.truncate v)
    .done (⟨first,last-first⟩,pair.2.2)

theorem prepare_eq (n : Nat) (args : Arguments) : Query.eval (prepare n args) = plan n args := by
  rw [prepare,Query.bind,evaluate_eq,plan]
  cases convertArgs args with
  | none => rfl
  | some triple => obtain ⟨x,y,z⟩ := triple; rfl

end JsProof.Test262.BufferSliceComposition
