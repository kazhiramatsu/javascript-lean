import FlowFunctionAliasGlobal

/-!
Two calls share a caller environment. Their formal-argument heaps are
private. The actual descriptor updates are committed to the global heap
before the first call and the second receives the first's captured names.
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

open FunctionAlias.Copy (first declared setupGlobals get update)

def callFrame (strict : Bool) (x : V) (y suffix : Text) (outer : Env) : Code World Frame :=
  (isolate (frame strict x y outer) (changeArgs suffix)).bind fun r => .done r.2

theorem callFrame_eq (strict x y suffix outer h) :
    effect (callFrame strict x y suffix outer) h =
      (update strict x y suffix outer).map (fun f => (f,h)) := by
  rw [callFrame,sequence,isolate_eq,store_effect,update_eq]
  cases update strict x y suffix outer <;> rfl

def collect (outer : Env) : Code World (List V) :=
  fetch (FunctionReturn.fetch "x" outer) fun x =>
  fetch (FunctionReturn.fetch "y" outer) fun y =>
  fetch (FunctionReturn.fetch "a" outer) fun a =>
  fetch (FunctionReturn.fetch "b" outer) fun b => .done [x,y,a,b]

def callPair (strict : Bool) (x y : V) (a b suffix : Text) : Code World (List V) :=
  let outer := [("x",x),("y",y),("a",text a),("b",text b)]
  (callFrame strict x a suffix outer).bind fun f =>
    (callFrame strict y b suffix f.captured).bind fun g => collect g.captured

theorem fetching (v : Option A) (k : A → Code World B) (h) :
    answer (fetch v k) h = (v >>= fun a => answer (k a) h) := by cases v <;> rfl

theorem callPair_eq (strict x y a b suffix h) :
    answer (callPair strict x y a b suffix) h = (do
      let outer := [("x",x),("y",y),("a",text a),("b",text b)]
      let f ← update strict x a suffix outer
      let g ← update strict y b suffix f.captured
      pure [← FunctionReturn.fetch "x" g.captured,← FunctionReturn.fetch "y" g.captured,
        ← FunctionReturn.fetch "a" g.captured,← FunctionReturn.fetch "b" g.captured]) := by
  dsimp only [callPair]
  rw [peeking (callFrame_eq ..)]
  apply continue_eq; intro f
  rw [peeking (callFrame_eq ..)]
  apply continue_eq; intro g
  rw [collect]
  repeat (rw [fetching]; apply continue_eq; intro)
  rfl

def copyReads (strict : Bool) (suffix : Text) : Code World (List V) := .read fun h =>
  let o := h.extra.globals
  fetch (get o first) fun
  | .object 5 =>
    fetch (get o "x") fun x =>
    fetch (get o "y") fun y =>
    fetch (get o "a") fun
    | .primitive (.text a) =>
      fetch (get o "b") fun
      | .primitive (.text b) => callPair strict x y a b suffix
      | _ => .blocked "expected b to be text"
    | _ => .blocked "expected a to be text"
  | _ => .blocked "unexpected function identity"

def caller (fixed : Bool) (form : Form) : World :=
  setup first 2 {globals := declared fixed form}

def copy (strict : Bool) (form : Form) (a b suffix : Text) : Code World (List V) :=
  (commit (setupOuter strict form a b)).bind fun _ => copyReads strict suffix

theorem copy_eq (fixed form strict a b suffix) :
    answer (copy strict form a b suffix) (caller fixed form) =
      FunctionAlias.Copy.run fixed form strict a b suffix := by
  rw [copy,answer,resume,commit_eq,FunctionAlias.Copy.run]
  change ((Option.map _ (store (setupOuter strict form a b) (declared fixed form)) >>=
    effect (copyReads strict suffix)).map Prod.fst) = _
  rw [outer_eq]
  cases setupGlobals fixed form strict a b with
  | none => rfl
  | some o =>
    rw [show ∀ {A B : Type} (v : A) (k : A → Option B), (some v >>= k) = k v from
      fun _ _ => rfl]
    rw [Option.map_some]; unfold copyReads
    rw [show ∀ {A B : Type} (v : A) (k : A → Option B), (some v >>= k) = k v from
      fun _ _ => rfl]
    rw [effect,← answer,fetching]
    apply continue_eq; intro fnValue
    cases fnValue with
    | object i =>
      match i with
      | 0 | 1 | 2 | 3 | 4 | _+6 => rfl
      | 5 =>
        dsimp only
        erw [fetching]
        apply continue_eq; intro x
        rw [fetching]
        apply continue_eq; intro y
        rw [fetching]
        apply continue_eq; intro av
        cases av with
        | primitive d =>
          cases d with
          | text av =>
            dsimp only
            rw [fetching]
            apply continue_eq; intro bv
            cases bv with
            | primitive e =>
              cases e with
              | text bv => exact callPair_eq ..
              | _ => rfl
            | _ => rfl
          | _ => rfl
        | _ => rfl
    | _ => rfl

end JsProof.Test262.FunctionAliasComposition
