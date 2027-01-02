import FlowArrayFromMutateMapper
import FlowArrayFromMutateCounter
import FlowArrayFromCellsTarget

/-! Connect both user functions to the call instructions of the shared
Array.from driver. The failing next path allocates only the error. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IteratorMutateComposition
open Flow.Linear (Code effect machine fetch insist require sequence isolate store)
open Flow (Runs)
open Objects (ObjectId Key)
open Values (Datum Number)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorCells (Memory Elements)
open IteratorCells.Id (source control global mapFn)
open IteratorMutate
open GeneratorMeta (V key flag)
open Compound.ArithmeticNumber (sum product quotient)
variable {p : IteratorMutate.Program} {h t : Memory} {out : IteratorCells.End}
  {i j n : Nat} {v : Datum}


open Flow.FromPlan (invoke invoke_effect Port Models)

def port (p : IteratorMutate.Program) : Port IteratorCells.State :=
  match p with
  | .counter _ n base failNext => IteratorCellsComposition.port (callCounter n base failNext) (!failNext)
  | _ => IteratorCellsComposition.port (callMap p) false

theorem models (p : IteratorMutate.Program) : Models (port p) p.ops := by
  cases p with
  | counter xs n base failNext =>
    have ok := IteratorCellsComposition.models (callCounter n base failNext) (!failNext)
    exact ⟨ok.length,ok.construct,ok.define,ok.finish⟩
  | _ => exact IteratorCellsComposition.models _ false

def invokeNext (xs : Elements) (n base : Nat) (failNext : Bool) (i : Nat) :=
  let p := IteratorMutate.Program.counter xs n base failNext
  invoke (port p) p.ops (.call (.object advanceFn) (.object i) [])

theorem advance_iff {xs : Elements} {base : Nat} {result : V} :
    Runs machine (invokeNext xs n base false i) h (.normal result) t ↔
      Runs machine (next n base i) h result t := by
  unfold invokeNext
  rw [Flow.Linear.runs_iff,invoke_effect (models _),ArrayFrom.invoke,Option.some.injEq,next_iff]
  rfl

theorem failed_iff {xs : Elements} {base : Nat} {status : Objects.Completion V} :
    Runs machine (invokeNext xs n base true i) h status t ↔
      IteratorCells.thrown h = (status,t) := by
  unfold invokeNext
  rw [Flow.Linear.runs_iff,invoke_effect (models _),ArrayFrom.invoke,Option.some.injEq]
  rfl

theorem call_iff {self x k result : V} (hasMapper : p.context.mapper = .object mapFn) :
    Runs machine (invoke (port p) p.ops (.call p.context.mapper self [x,k])) h (.normal result) t ↔
      Runs machine (callback p self x k) h result t := by
  rw [Flow.Linear.runs_iff,invoke_effect (models _),ArrayFrom.invoke,Option.some.injEq,mapped_iff,hasMapper]
  cases p with
  | counter => cases hasMapper
  | _ => rfl

end JsProof.Test262.IteratorMutateComposition
