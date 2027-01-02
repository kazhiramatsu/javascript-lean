import FlowFunctionAliasNest

/-!
By-value calls. Object identity is retained through either argument path.
For primitive arguments each activation updates its own frame, and the two
index projections account for the strict-mode mapping distinction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionAliasComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Calls Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (World State Frame Env enter setup readAt putAt)
open FunctionNew (Form base)
open FunctionAlias (Mode)
open FunctionAlias.Copy (text)
open FunctionNewComposition (ordinary ordinary_eq)
open FunctionReturnComposition (declare declare_eq read read_eq put put_eq result result_eq
  inspect inspect_eq create create_eq lift lift_bind start answer answer_iff after peeking seeing)
open EvalBaseComposition (fresh fresh_eq Compiled Models)
variable {A B S : Type} {h t : World} {i j : ObjectId} {x y : V}
  {strict : Bool} {p : FunctionAlias.Program}

open FunctionAlias.ObjectArgument (Field heap written code)
open FunctionReturnComposition (assign assign_eq)

def argument (strict : Bool) (field : Field) (j : ObjectId) (x : V) :
    Code World (TryFlow.Result V) :=
  let f := enter strict field.names [.object j]
  fetch (if field.direct then f.get "__arg" else some (f.argument 0)) fun
  | .object i => assign i field.name x
  | _ => .blocked "expected the supplied object"

theorem argument_eq (strict field x) (h : World) :
    effect (argument strict field 6 x) h = code strict field x h := by
  rw [code,FunctionAlias.ObjectArgument.points_to]
  change effect (fetch (FunctionAlias.ObjectArgument.same strict field 6) _) h = _
  rw [FunctionAlias.ObjectArgument.points_to]
  exact assign_eq ..

def objectCall (strict : Bool) (field : Field) (x : V) : Code World V :=
  (fresh {prototype := some 0}).bind fun j =>
    (ReturnFlowComposition.invoke .undef (argument strict field j x)).bind fun
    | .ok (.primitive .undef) => read j field.name
    | _ => .blocked "unsupported return"

theorem object_result (strict field x) :
    Trace (objectCall strict field x) (setup "__func" field.names.length) x (written field x) := by
  obtain ⟨_,call,got,_⟩ := FunctionAlias.ObjectArgument.reaches_caller strict field x
  refine bind_iff.mpr ⟨6,heap field,trace_iff.mpr rfl,?_⟩
  exact bind_iff.mpr ⟨.ok .undef,_,(ReturnFlowComposition.invoke_iff
    (argument_eq strict field x)).mpr call,FunctionNewComposition.read_iff.mpr got⟩

theorem object_eq (strict field x) :
    answer (objectCall strict field x) (setup "__func" field.names.length) =
      FunctionAlias.ObjectArgument.run strict field x :=
  (answer_iff.mpr ⟨_,object_result ..⟩).trans
    (FunctionAlias.ObjectArgument.reaches_caller strict field x).2.2.2.symm

def changeArgs (suffix : Text) : Code Frame Unit := .read fun f =>
  fetch (f.get "arg1") fun a => fetch (LexicalInit.plusOne a) fun next =>
    .write (f.assign "arg1" next) (.read fun g => fetch (g.get "arg2") fun
      | .primitive (.text b) => .write (g.assign "arg2" (text (b ++ suffix))) (.done ())
      | _ => .blocked "expected text")

def frame (strict : Bool) (x : V) (y : Text) (outer : Env) :=
  enter strict ["arg1","arg2"] [x,text y] outer

theorem update_eq (strict x y suffix outer) :
    store (changeArgs suffix) (frame strict x y outer) =
      FunctionAlias.Copy.update strict x y suffix outer := by
  unfold FunctionAlias.Copy.update
  dsimp only
  rw [changeArgs,store_read]
  apply store_lookup; intro a
  apply store_lookup; intro next
  rw [store_write,store_read]
  apply store_lookup; intro v
  cases v with
  | primitive d => cases d <;> rfl
  | _ => rfl

theorem mapped {next : V} (inc : LexicalInit.plusOne x = some next)
    (strict y suffix outer) :
    ∃ g, Trace (changeArgs suffix) (frame strict x y outer) () g ∧
      g.captured = outer ∧ g.get "arg1" = some next ∧ g.get "arg2" = some (text (y ++ suffix)) ∧
      g.argument 0 = (if strict then x else next) ∧
      g.argument 1 = (if strict then text y else text (y ++ suffix)) := by
  obtain ⟨ok,rest⟩ := FunctionAlias.Copy.local_only inc strict y suffix outer
  exact ⟨_,store_trace.mpr ((update_eq ..).trans ok),rest⟩

end JsProof.Test262.FunctionAliasComposition
