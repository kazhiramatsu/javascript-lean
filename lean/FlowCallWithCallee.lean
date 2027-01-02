import FlowCallWithEffects

/-!
The arguments object and the first actual are distinct. The arguments
object exposes Symbol.iterator at a different identity from the
unscopables lookup. Only the selected callee property and global b
are assigned, with return inside or outside the with statement.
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

open CallWith.Callee (context)
open WithCaptureComposition (writeUsing Side)

theorem writeUsing_eq {f rhs} (law : Side f rhs) (c owner declaration s) :
    effect (writeUsing c owner f declaration) s = (do
      let (out,h) ← WithEval.assign c s.chain owner (rhs s.chain) s.heap
      pure (TryFlow.Result.normal (if declaration then none else some out),State.mk s.chain h)) := by
  rw [writeUsing,sequence,inStore_eq,WithEvalComposition.assign_eq (law _)]
  cases WithEval.assign c s.chain owner (rhs s.chain) s.heap <;> rfl

def nameWrite (name : String) (owner : Record) (v : V) :=
  writeUsing (context name) owner (constant v) false

theorem nameWrite_eq (name owner v s) :
    effect (nameWrite name owner v) s = CallWith.Callee.writeName name owner v s :=
  writeUsing_eq (constant_eq v) (context name) owner false s

def retrieve := inStore fun rs =>
  WithEvalComposition.load (context "arguments") rs (.frame 0)

theorem retrieve_eq : Models retrieve CallWith.Callee.retrieve := by
  intro s
  rw [retrieve,inStore_eq,WithEvalComposition.load_eq]; rfl

def finish : Block := retrieve.bind fun v => .done (.returned v)

theorem finish_eq (s) : effect finish s = CallWith.Callee.done s := by
  rw [finish,with_step retrieve_eq,CallWith.Callee.done];rfl

def changes (x : V) :=
  follow (nameWrite "callee" environment x) (nameWrite "b" globalScope (flag true))

theorem changes_eq (x s) : effect (changes x) s =
    BlockAbrupt.follow (CallWith.Callee.writeName "callee" environment x)
      (CallWith.Callee.writeName "b" globalScope (flag true)) s :=
  follow_eq (nameWrite_eq "callee" environment x) (nameWrite_eq "b" globalScope (flag true)) s

def callee (named : Bool) (x : V) :=
  retrieve.bind fun v =>
    if named then under v (follow (changes x) finish)
    else follow (under v (changes x)) finish

theorem callee_eq (named x s) : effect (callee named x) s = CallWith.Callee.body named x s := by
  rw [callee,with_step retrieve_eq,CallWith.Callee.body]
  apply continue_eq;rintro ⟨v,h⟩
  cases named with
  | false => exact follow_eq (under_eq (changes_eq x) v) finish_eq _
  | true => exact under_eq (follow_eq (changes_eq x) finish_eq) v _

def select (named : Bool) (rs : Chain) : Code Store Unit :=
  if named then (WithEvalComposition.load (ctx "f") rs globalScope).bind fun
    | .object 4 => .done ()
    | _ => .blocked "unexpected named function"
  else .done ()

def invoke (named : Bool) (x : V) := inStore fun rs =>
  (select named rs).bind fun _ =>
  (WithEvalComposition.load (ctx "__obj") rs globalScope).bind fun
    | .object 2 => returned (.frame 0 :: rs) (callee named x)
    | _ => .blocked "unexpected argument"

theorem select_eq (named) (s : State) : store (select named s.chain) s.heap =
    (if named then do
      let (.object 4,h) ← WithCapture.load "f" globalScope s | none
      pure h
    else pure s.heap) := by
  cases named with
  | false => rfl
  | true =>
    rw [select,ite_eq_left rfl,ite_eq_left rfl,store_bind,WithEvalComposition.load_eq,WithCapture.load]
    apply continue_eq;rintro ⟨x,h⟩
    cases x with
    | object i => match i with
      | 0 | 1 | 2 | 3 | 4 | _+5 => rfl
    | _ => rfl

def resumeArg (named : Bool) (x : V) (rs : Chain) (t : Store) := do
  let (.object 2,h) ← WithCapture.load "__obj" globalScope ⟨rs,t⟩ | none
  WithCapture.returned (CallWith.Callee.body named x) ⟨.frame 0::rs,h⟩

theorem invoke_eq (named x) : Models (invoke named x) (CallWith.Callee.invoke named x) := by
  intro s
  rw [invoke,inStore_eq,resume,select_eq,CallWith.Callee.invoke]
  apply congrArg
  refine Eq.trans (b := (_ >>= resumeArg named x s.chain)) (continue_eq ?_) ?_
  · intro t
    rw [sequence,WithEvalComposition.load_eq,resumeArg,WithCapture.load]
    apply continue_eq;rintro ⟨v,h⟩
    cases v with
    | object i =>
      match i with
      | 0 | 1 | _+3 => rfl
      | 2 => exact returned_eq (callee_eq named x) _ _
    | _ => rfl
  · cases named with
    | false => rfl
    | true =>
      dsimp only [↓reduceIte]
      cases WithCapture.load "f" globalScope s with
      | none => rfl
      | some y =>
        rcases y with ⟨v,h⟩
        cases v with
        | object i => match i with
          | 0 | 1 | 2 | 3 | 4 | _+5 => rfl
        | _ => rfl

end JsProof.Test262.CallWithComposition
