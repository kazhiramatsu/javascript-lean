import FlowTypedStaticValuesAllocate
import FlowTypedSequenceDrive
import FlowLinearOptional

/-! A failed primitive conversion propagates its abrupt completion
without adding a cell to the raw write column. The allocation guard
separately verifies both the requested size and fresh target address. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticValuesComposition
open TypedStaticValues
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays (Element)
open Objects.DataViews (Encoding History Admits)
open TypedArrayStates (target targetId)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require require_iff isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open ByteConversions (Column atIndex)
open TypedArrayFactoryComposition (followed required build build_iff)
variable {b : Batch} {h : Memory} {e : Element} {z : End TypedStaticValues.State}
  {xs ys : Column} {p : TypedStaticValues.Program} {le : Bool} {f : Factory}
open Objects.TypedArrays.Species (number)
open Flow.Linear (continue_eq lookup_eq)

def size (i : Nat) : Code Memory (Objects.Completion Nat) :=
  .read fun h => fetch (Objects.Iteration.Indexed.size h i) fun n => .done (.normal n)

theorem size_effect (i : Nat) (h : Memory) :
    effect (size i) h = (Objects.Iteration.Indexed.size h i).map fun n => (.normal n,h) := by
  rw [size,effect]
  cases Objects.Iteration.Indexed.size h i <;> rfl

def create (b : Batch) (id : Nat) (args : List V) : Code Memory (Objects.Completion V) :=
  require (id = b.ctor ∧ args = [number b.input.size]) <| .read fun h =>
    require (h.extra.made = false ∧ h.nodes.length ≤ targetId) <|
      let count := if b.custom then h.extra.count + 1 else h.extra.count
      .write {h with extra := {h.extra with made := true,count := count}}
        (.done (.normal target))

theorem create_effect (b : Batch) (id : Nat) (args : List V) (h : Memory) :
    effect (create b id args) h = construct b h id args := by
  rw [create,Flow.Linear.require_eq,construct]
  apply continue_eq
  intro _
  rw [effect,Flow.Linear.require_eq]
  exact continue_eq fun _ => rfl

def put (big : Bool) (n id k : Nat) (x : V) : Code Memory (Objects.Completion Unit) :=
  .read fun h =>
    require (h.extra.made ∧ id = targetId ∧ k = h.extra.raw.length ∧ k < n) <|
      match x with
      | .symbol _ => .done .typeError
      | .primitive v => fetch (TypedArrayWrite.scalar big v) fun
        | .normal _ => .write {h with extra := {h.extra with raw := h.extra.raw ++ [v]}}
            (.done (.normal ()))
        | .typeError => .done .typeError
        | .throwValue thrown => .done (.throwValue thrown)
      | .object _ => .blocked "object conversion requires user code"

theorem put_effect (big : Bool) (n id k : Nat) (x : V) (h : Memory) :
    effect (put big n id k x) h = write big n h id k x := by
  unfold write
  rw [put,effect,Flow.Linear.require_eq]
  apply continue_eq
  intro _
  cases x with
  | primitive d =>
    apply lookup_eq
    intro result
    cases result <;> rfl
  | _ => rfl

def port (b : Batch) : Flow.TypedSequence.Port TypedStaticValues.State where
  length := size
  construct := create b
  put := put b.g.big b.input.size

theorem models (b : Batch) (e : Element) : Flow.TypedSequence.Models (port b) (ops b e) :=
  ⟨size_effect,create_effect b,put_effect _ _⟩

end JsProof.Test262.TypedStaticValuesComposition
