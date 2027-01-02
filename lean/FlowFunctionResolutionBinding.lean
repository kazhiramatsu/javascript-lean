import FlowFunctionResolutionCase

/-!
Deletion in the caller and in a local frame. The outer assignment
precedes entry into the local frame. The function reads ALIVE only
after attempting to delete the binding. Strict input is excluded.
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

open FunctionResolution.Binding (Record initial entered)
open EvalObject (put put_eq)

def outer (x : V) : Code Record Unit := .read fun r =>
  (isolate r.globals (put (key "ALIVE") x)).bind fun v =>
    .write {r with globals := v.2} (.done ())

theorem outer_eq (x r) :
    store (outer x) r = FunctionResolution.Binding.outer r x := by
  rw [outer,store_read,store_bind,isolate_eq,store_effect,put_eq,FunctionResolution.Binding.outer]
  cases LexicalDynamic.put r.globals (key "ALIVE") x <;> rfl

def remove (strict : Bool) : Code Record Bool :=
  insist (!strict) (.read fun r =>
    if (FunctionReturn.fetch "__func" r.locals).isSome then .done false
    else (isolate (VariableGlobal.world r.globals) (erase (.name "__func"))).bind fun
      | (.normal status,t) => fetch (t.node 0) fun g =>
          .write {r with globals := g} (.done status)
      | _ => .blocked "unexpected delete error")

theorem remove_eq (strict r) : effect (remove strict) r = FunctionResolution.Binding.remove strict r := by
  rw [remove,test,FunctionResolution.Binding.remove]
  apply continue_eq; intro _
  rw [effect]
  split
  · rfl
  · rw [sequence,isolate_eq,erase_eq]
    rcases VariableGlobal.erase r.globals (.name "__func") with _|⟨result,t⟩
    · rfl
    · cases result with
      | normal status =>
        rw [Option.map_some,some_bind,some_bind]
        exact Flow.Linear.lookup _ _ _
      | _ => rfl

def alive : Code Record V := .read fun r =>
  fetch (FunctionResolution.Binding.lookup r) fun
  | .object i => insist (r.functions.contains i) (fetch (value r.globals (.name "ALIVE")) .done)
  | _ => .blocked "unresolved closure"

theorem alive_eq (r) : effect alive r =
    (FunctionResolution.Binding.call r).map (fun v => (v,r)) := by
  rw [alive,effect,FunctionResolution.Binding.call]
  cases FunctionResolution.Binding.lookup r with
  | none => rfl
  | some v =>
    cases v with
    | object i =>
      rw [some_bind]; dsimp only [fetch]
      cases r.functions.contains i <;> cases value r.globals (.name "ALIVE") <;> rfl
    | _ => rfl

def deletion (strict inside : Bool) (x : V) : Code Record (List V) :=
  (outer x).bind fun _ => .read fun g =>
  .write (entered inside g) ((remove strict).bind fun del =>
    alive.bind fun v => .done [flag del,v])

theorem deletion_eq (strict inside x) : view (deletion strict inside x) (initial inside) =
    FunctionResolution.Binding.run strict inside x := by
  rw [deletion,next,outer_eq,FunctionResolution.Binding.run]
  apply continue_eq; intro g
  rw [view,effect,effect,← view,after,remove_eq]
  apply continue_eq; rintro ⟨del,u⟩
  dsimp only
  rw [peeking (alive_eq ..)];rfl

theorem strict_blocked (r t b) : ¬ Trace (remove true) r b t := by
  intro bad; cases Flow.VM.execution_iff.mp bad

end JsProof.Test262.FunctionResolutionComposition
