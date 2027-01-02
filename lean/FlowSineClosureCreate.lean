import FlowFunctionNewCreate
import FlowEvalObject
import FlowLinearGuard
import FlowLinearIsolate
import Test262SineClosure

/-!
Make the three ordinary functions with their distinct prototypes.
The wrapper must resolve Math and read the actual sin data property
from the resulting memory. The numerical approximation is a parameter
of every statement below.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.SineClosureComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object ObjectId Heap)
open GeneratorMeta (V key ascii)
open Values (Number Text)
open FunctionNewComposition (ordinary ordinary_eq)
open SineClosure (Approx Sample Computes sine wrap wrapper factory returned callback
  allocate builtins delta half difference global visible)
open Compound.BinaryArithmetic (sum quotient)
variable {strict wrapped : Bool} {impl : Approx} {x : Number} {s : Sample}
  {t : Object} {p : SineClosure.Program} {out : SineClosure.Result}

def create : Code (Heap Unit) SineClosure.HeapIds :=
  (ordinary "derivative" 2).bind fun a =>
  (ordinary "sinx" 1).bind fun b =>
  (ordinary "" 1).bind fun c =>
    .read fun h => .done ⟨a,b,c,h⟩

theorem created : Trace create builtins allocate allocate.memory := by
  rw [Trace,trace_iff,create,sequence,ordinary_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,ordinary_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,ordinary_eq];rfl

def method (f : FunctionReturn.Frame) : Code (Heap Unit) V :=
  fetch (f.get "Math") fun
    | .object i => FunctionNewComposition.read FunctionNew.deny i (key "sin") 1
    | _ => .blocked "Math is not an object"

theorem found (strict x) :
    Trace (method (wrapper strict x)) allocate.memory (.object 4) allocate.memory := by
  have localMath : (wrapper strict x).get "Math" = some (.object 5) := rfl
  rw [method,localMath,fetch,FunctionNewComposition.read_iff]
  exact (SineClosure.method strict x).2

def invoke (impl : Approx) (strict : Bool) (id : ObjectId) (x : Number) :
    Code (Heap Unit) Number :=
  if id = 4 then .done (sine impl x)
  else require (id = allocate.callback) <|
    let f := wrapper strict x
    (method f).bind fun
      | .object k => require (k = 4) <|
        fetch (f.get "x") fun
          | .primitive (.number arg) => .done (sine impl arg)
          | _ => .blocked "argument is not numeric"
      | _ => .blocked "invalid sin property"

theorem called (impl strict wrapped x) :
    effect (invoke impl strict (callback wrapped) x) allocate.memory =
      some (sine impl x,allocate.memory) := by
  cases wrapped with
  | false => rfl
  | true =>
    have wrapperId : allocate.callback ≠ 4 := by
      rw [SineClosure.allocated.2.1];decide
    change effect (invoke impl strict allocate.callback x) allocate.memory = _
    rw [invoke,ite_eq_right wrapperId,require,ite_eq_left rfl,sequence,trace_iff.mp (found ..)]
    rfl

theorem invoke_eq (impl strict id x) :
    effect (invoke impl strict id x) allocate.memory =
      (SineClosure.invoke impl strict id x).map fun a => (a,allocate.memory) := by
  by_cases direct : id = 4
  · subst id;exact called impl strict false x
  by_cases indirect : id = allocate.callback
  · subst id
    rw [(SineClosure.invoke_both impl strict x).1]
    exact called impl strict true x
  rw [invoke,ite_eq_right direct,require,ite_eq_right indirect,
    SineClosure.invoke,ite_eq_right direct,guard,ite_eq_right indirect]
  rfl

end JsProof.Test262.SineClosureComposition
