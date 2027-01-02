import FlowEvalCellsStart

/-!
The return state carries the mutable store and an optional escaped closure.
The deletion branch captures a lexical path after removing the cell. The
assignment branch reads the new value through a separate resolution before
publishing it. Both return the full store consumed by subsequent checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalCellsComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects.Compound
open EvalCells (Store Memory Location Cell Scope Heap localId localFrame evalId top root context)
open EvalPreflight (Destination)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
variable {s t u : Store} {caller strict direct : Bool} {x : String} {v : V}
  {loc : Location} {h : Heap} {chain : Scope} {r : Env.Record}
open EvalCells (FunctionBody)
variable {f : Option FunctionBody} {d : Destination}
open EvalCells (Body Change Closure ReturnState active sameHeap)
variable {b : Body} {p : EvalCells.Program} {c : Closure} {input out : ReturnState}


variable {A B : Type}

def current : Projection Store ReturnState :=
  projection ReturnState.store (fun state s => {state with store := s})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def use (x : Code Store A) (k : A → Code ReturnState B) : Code ReturnState B :=
  (current.lift id x).bind k

theorem use_eq (x : Code Store A) (k : A → Code ReturnState B) (input : ReturnState) :
    effect (use x k) input = (effect x input.store >>= fun result =>
      effect (k result.1) {input with store := result.2}) := by
  rw [use,sequence,lift_eq]
  dsimp only [current,projection]
  cases effect x input.store <;> rfl

theorem use_unit (x : Code Store Unit) (k : Code ReturnState B) (input : ReturnState) :
    effect (use x (fun _ => k)) input =
      (store x input.store >>= fun s => effect k {input with store := s}) := by
  rw [use_eq,store_effect]
  cases store x input.store <;> rfl

theorem use_read (chain : Scope) (r : Env.Record) (x : String)
    (k : V → Code ReturnState B) (input : ReturnState) :
    effect (use (readValue chain r x) k) input =
      (EvalCells.readValue input.store chain r x >>= fun v => effect (k v) input) := by
  rw [use_eq,readValue_eq]
  cases EvalCells.readValue input.store chain r x <;> rfl

def leave (v : V) (c : Option Closure) : Code ReturnState V :=
  .read fun r => .write {r with escaped := c} (.done v)

def saveDeleted (x : String) : Code ReturnState V :=
  use (deleteLocal x) fun _ =>
   use (capture active x "postDeletion") fun c =>
    use (publish "postDeletion" (.object c.id)) fun _ => leave (.object c.id) (some c)

theorem saveDeleted_eq (x : String) (input : ReturnState) :
    effect (saveDeleted x) input = EvalCells.saveDeleted input.store x := by
  rw [saveDeleted,use_unit,deleteLocal_eq,EvalCells.saveDeleted]
  apply continue_eq;intro s
  rw [use_eq,capture_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [use_unit,publish_eq]
  apply continue_eq;intro _;rfl

def saveAssigned (x : String) (n : Nat) : Code ReturnState V :=
  use (writeLocal x (num n)) fun _ =>
   use (readValue active localFrame x) fun v =>
    use (publish "postAssignment" v) fun _ => leave v none

theorem saveAssigned_eq (x : String) (n : Nat) (input : ReturnState) :
    effect (saveAssigned x n) input = EvalCells.saveAssigned input.store x n := by
  rw [saveAssigned,use_unit,writeLocal_eq,EvalCells.saveAssigned]
  apply continue_eq;intro s
  rw [use_read]
  apply continue_eq;intro v
  rw [use_unit,publish_eq]
  apply continue_eq;intro _;rfl

def finish (b : Body) (v : V) :=
  match b.change with
  | .untouched => leave v none
  | .deletion => saveDeleted b.name
  | .overwrite n => saveAssigned b.name n

theorem finish_eq (b : Body) (v : V) (input : ReturnState) :
    effect (finish b v) input = EvalCells.finish b v input.store := by
  rw [finish,EvalCells.finish]
  cases b.change with
  | untouched => rfl
  | deletion => exact saveDeleted_eq ..
  | overwrite n => exact saveAssigned_eq ..

end JsProof.Test262.EvalCellsComposition
