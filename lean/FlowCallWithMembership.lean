import FlowCallWithPlacement

/-!
All possible spellings of the function key in the source profile
are quantified. Observations use an isolated ordinary Get, as the
original projection discards that query's resulting heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallWithComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap)
open Objects.Compound
open Values (Text)
open GeneratorMeta (V key num flag str)
open FunctionResolution (string)
open WithCapture (Memory Store State Chain Record Action ctx data variableSlot)
open WithCaptureComposition (Block Right Models saved inStore inStore_eq load load_eq normal
  normal_eq write write_eq constant constant_eq under under_eq close close_eq capture capture_eq
  call call_eq raise raise_eq with_step with_store with_project returned returned_eq)
open ReturnFlowComposition (follow follow_eq)
open FunctionResolutionComposition (CasePlan view view_iff after next peeking fetching seeing some_bind)
open WithEval (globalScope environment)
variable {A B : Type} {s t u : State} {h g : Store} {v : V} {op : Action}

open CallWith.Captured (fresh)
open CallWith.FunctionKey (keys spelling)

def read (h : Store) (i : ObjectId) (x : String) : Code State V :=
  (isolate h (WithEnvironment.get (ctx x).calls i (key x))).bind fun
    | (.normal v,_) => .done v
    | _ => .blocked "abrupt field read"

theorem read_eq (h i x s) : effect (read h i x) s =
    (CallWith.read h i x).map fun v => (v,s) := by
  rw [read,sequence,isolate_eq,WithEnvironment.get_eq,CallWith.read]
  cases Objects.get (ctx x).calls h i (key x) (.object i) h.nodes.length with
  | none => rfl
  | some z => obtain ⟨out,t⟩ := z;cases out <;> rfl

def membership (a b : Text) : Code State (List V) :=
  (normal (withName globalScope captureA)).bind fun _ => .read fun s =>
    fetch (s.heap.node 1) fun holder =>
    fetch (s.heap.node 0) fun global =>
    (read s.heap 0 "__func").bind fun
      | .object i =>
        fetch (WithCapture.find i s.heap.extra.code) fun _ =>
          .done [flag (holder.own (key "__func")).isSome,flag (global.own (key "__func")).isSome,
            flag (Objects.ForIn.recorded (spelling a b) keys),flag (decide (Objects.Value.object i = .undef))]
      | _ => .blocked "missing function"

theorem observing (k : State → Code State A) (s) :
    view (.read k) s = view (k s) s := rfl

theorem membership_eq (x y a b) :
    view (membership a b) (fresh x y) = CallWith.FunctionKey.run x y a b := by
  rw [membership,next,normal_eq (withName_eq captureA_eq _),CallWith.FunctionKey.run]
  apply continue_eq;intro s
  rw [observing,fetching];apply continue_eq;intro holder
  rw [fetching];apply continue_eq;intro global
  rw [peeking (read_eq ..)]
  apply continue_eq;intro v
  cases v with
  | object i =>
    dsimp only
    rw [fetching];rfl
  | _ => rfl

theorem spelling_independent (x y a b) : ∃ t,
    Trace (membership a b) (fresh x y) [flag false,flag true,flag false,flag false] t := by
  exact (view_iff (p := ⟨State,fresh x y,membership a b⟩)).mpr
    ((membership_eq ..).trans (CallWith.FunctionKey.universal x y a b))

end JsProof.Test262.CallWithComposition
