import FlowEvalObject
import FlowClassRemove
import FlowFunctionReturnWorld
import Test262FunctionResolution

/-!
The projected Script variable object has no global lexical shadow.
Reserving var cells is ordered and idempotent on existing names.
Identifier and computed property references share data cells. The
separate delete operation skips GetValue, while a self assignment
must first finish reading the right-hand side.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionResolutionComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (World State Frame Env enter bodyAt)
open FunctionNew (Form base)
open FunctionResolution (Mode string)
open VariableGlobal (Reference value global)
open VariableHoist (populate)
variable {A B S : Type} {g t : Object} {h u : World} {i j : ObjectId} {x y : V}
  {strict : Bool} {p : FunctionResolution.Program}

def reserve (config : Bool) (k : Key) : Code Object Unit := .read fun g =>
  if (g.own k).isSome then .done ()
  else .write (g.put k (VariableHoist.variableSlot config)) (.done ())

theorem reserve_eq (config k g) :
    store (reserve config k) g = some (VariableHoist.reserve config g k) := by
  rw [reserve,store_read,VariableHoist.reserve]; split <;> rfl

def fill (config : Bool) : List Key → Code Object Unit
  | [] => .done ()
  | k :: ks => (reserve config k).bind fun _ => fill config ks

theorem fill_eq (config ks g) : store (fill config ks) g = some (populate config g ks) := by
  induction ks generalizing g with
  | nil => rfl
  | cons k ks ih =>
    rw [fill,store_then,reserve_eq,populate]
    exact ih _

theorem reserve_iff {config ks} :
    Trace (fill config ks) g () t ↔ t = populate config g ks := by
  rw [Trace,store_trace,fill_eq,Option.some.injEq,eq_comm]

theorem allocated {config ks k} (ok : Trace (fill config ks) {} () t) :
    t.own k = some (VariableHoist.variableSlot config) ↔ k ∈ ks := by
  rw [reserve_iff.mp ok]; exact VariableHoist.binding_iff

theorem retained {config ks k d} (hit : g.own k = some d)
    (ok : Trace (fill config ks) g () t) : t.own k = some d := by
  rw [reserve_iff.mp ok]; exact VariableHoist.retained hit _ _

def read (r : Reference) := EvalObject.value r.target

theorem read_eq (r g) : effect (read r) g = (value g r).map (fun x => (x,g)) := by
  rw [read,EvalObject.value,effect,value]
  cases g.own r.target with
  | none => rfl
  | some d => cases d <;> rfl

def write (r : Reference) (v : V) := EvalObject.put r.target v

theorem write_eq (r v g) : store (write r v) g = VariableGlobal.write g r v :=
  EvalObject.put_eq ..

def erase (r : Reference) : Code (Heap Unit) (Objects.Completion Bool) :=
  Flow.OrdinaryAccess.remove 0 r.target

theorem erase_eq (r g) :
    effect (erase r) (VariableGlobal.world g) = VariableGlobal.erase g r :=
  implementation_eq (Flow.OrdinaryAccess.remove_iff ..) _

abbrev Statement := Code Object (TryFlow.Result V)

def self (k : Key) : Statement := .read fun g =>
  match g.own k with
  | none => .done (.thrown VariableHoist.reference)
  | some (.data v true _ _) =>
    (EvalObject.put k v).bind fun _ => .done (.normal (some v))
  | _ => .blocked "unsupported self assignment"

theorem self_eq (k g) : effect (self k) g = VariableHoist.selfAssign k g := by
  rw [self,effect,VariableHoist.selfAssign]
  cases g.own k with
  | none => rfl
  | some d =>
    cases d with
    | data v w e c =>
      cases w with
      | false => rfl
      | true => dsimp only; rw [resume,EvalObject.put_eq]; rfl
    | accessor => rfl

end JsProof.Test262.FunctionResolutionComposition
