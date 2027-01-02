import FlowCallArgumentsDetach

/-!
Observe the removed index before optional recreation, then the saved
formal. Each distinct call to readLength gets a private arguments heap
with the actual count, independent of the number of formal parameters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallArgumentsComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Key)
open Objects.Assign (indexKey lengthKey)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (Frame Env enter)
open FunctionResolution (string)
open FunctionResolutionComposition (CasePlan view view_iff after next peeking accessing fetching seeing some_bind)
open CallArguments (Mode State Store make count readKey readAt start)
variable {A B S : Type} {s t u : State} {h g : Store}
  {strict : Bool} {p : CallArguments.Program}

def update : Option Nat → Code State Unit
  | none => .done ()
  | some n => assign (num n)

theorem update_eq (x s) : store (update x) s = CallArguments.update s x := by
  cases x <;> first | rfl | exact assign_eq ..

def finish (x : V) (restored : Option (Text × Text)) : Code State (List V) :=
  match restored with
  | none => .read fun s => .done [x,s.param.value]
  | some (a,_) => (recreate (string a)).bind fun _ => .read fun s =>
    (atHeap s.heap (indexKey 0)).bind fun y => .done [x,y,s.param.value]

theorem finish_eq (x restored s) :
    view (finish x restored) s = (do pure (x :: (← CallArguments.after s restored))) := by
  cases restored with
  | none => rfl
  | some pair =>
    obtain ⟨a,b⟩ := pair
    rw [finish,next,recreate_eq,CallArguments.after]
    cases CallArguments.recreate s (string a) with
    | none => rfl
    | some t =>
      rw [some_bind,some_bind,view,effect,← view,peeking (atHeap_eq ..),readAt]
      cases readKey t.heap (indexKey 0) <;> rfl

def dropIndex (replacement : Option Nat) (restored : Option (Text × Text)) : Code State (List V) :=
  (update replacement).bind fun _ => erase.bind fun
  | false => .blocked "arguments index could not be deleted"
  | true => .read fun t =>
    (atHeap t.heap (indexKey 0)).bind fun x => finish x restored

theorem drop_eq (strict v replacement restored) :
    view (dropIndex replacement restored) (start strict (num v)) =
      CallArguments.dropIndex strict v replacement restored := by
  rw [dropIndex,next,update_eq,CallArguments.dropIndex]
  apply continue_eq; intro h
  rw [after,erase_eq]
  apply continue_eq; rintro ⟨b,s⟩
  cases b with
  | false => rfl
  | true =>
    dsimp only
    rw [view,effect,← view,peeking (atHeap_eq ..)]
    apply continue_eq; intro x; exact finish_eq ..

def length (strict three : Bool) (args : List V) : Code Unit V :=
  let names := if three then ["param1","param2","param3"] else []
  let f := (enter strict names args).assign "arguments" (.object 1)
  fetch (f.get "arguments") fun
  | .object 1 => atHeap (make strict f.actual) lengthKey
  | _ => .blocked "unbound arguments object"

theorem length_eq (strict three args) :
    Query.eval (length strict three args) = CallArguments.readLength strict three args := by
  have e : length strict three args = atHeap (make strict args) lengthKey := rfl
  rw [e,Query.eval,atHeap_eq,CallArguments.arguments_length]
  change ((count (make strict args)).map _).map _ = _
  rw [CallArguments.count_actual]; rfl

def lengths (strict three : Bool) (a b c : Text) (x y : Nat) (zero : Option Nat) : Code Unit (List V) :=
  (length strict three [string a]).bind fun u =>
  (length strict three [string b,string c,num x,num y,.object 2]).bind fun v =>
  if zero.isSome then (length strict three []).bind fun w => .done [u,v,w]
  else .done [u,v]

theorem lengths_eq (strict three a b c x y zero) : view (lengths strict three a b c x y zero) () =
    CallArguments.lengths strict three a b c x y zero := by
  change Query.eval _ = _
  rw [lengths,Query.bind,length_eq,CallArguments.lengths]
  apply continue_eq; intro u
  rw [Query.bind,length_eq]
  apply continue_eq; intro v
  split
  · rw [Query.bind,length_eq];rfl
  · rfl

end JsProof.Test262.CallArgumentsComposition
