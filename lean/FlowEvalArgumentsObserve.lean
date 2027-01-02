import FlowEvalArgumentsFrame
import FlowAnnexIterationPull

/-!
Ordinary property access checks the thrown object's inherited constructor. Successful assertions preserve the exact post-eval heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalArgumentsComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff bind_iff done_iff unique)
open Values (Text)
open GeneratorMeta (V num)
open Objects.CallSequence (Argument)
open EvalArguments (Answer)
variable {S P : Type} {s t u : Objects.Heap S} {pre vs : List V}
  {args tail : List (Argument S)} {out : Objects.Completion (List V)}
  {strings strict : Bool}
open EvalArguments (Frame Store Inputs text cursorOps stepped)
variable {h w z : Store} {p : EvalArguments.Program} {a : Inputs}

def caught (id : Nat) : Code Store Unit := .read fun h =>
  (AnnexIteration.read EvalArguments.uncallable id (GeneratorMeta.key "constructor")
    (.object id) h.nodes.length).bind fun
  | .normal (.object 8) => .done ()
  | _ => .blocked "wrong constructor"

theorem caught_eq (id h) : store (caught id) h = EvalArguments.caught h id := by
  rw [caught,store_read,EvalArguments.caught]
  apply store_on (AnnexIteration.read_eq ..)
  intro c t
  cases c with
  | normal v => cases v with
    | object i =>
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _+9 => rfl
    | _ => rfl
  | _ => rfl

def verify (ok : Prop) [Decidable ok] : Code Store Unit := require ok (.done ())

theorem verify_eq (ok : Prop) [Decidable ok] (h) :
    store (verify ok) h = EvalArguments.readBack h ok := by
  rw [verify,store_require,EvalArguments.readBack]
  rfl

def observe : EvalArguments.Program → Answer → Code Store Unit
  | .abrupt,.evaluated (.thrown (.object i)) => caught i
  | .empty,.evaluated (.normal .undef) => .done ()
  | .first _ _ n,.evaluated (.normal _) => .read fun h => verify (h.extra.globalX = some (num n))
  | .exhausted count,.evaluated (.normal .undef) => .read fun h => verify (h.extra.calls = count)
  | .scope _ _ _ n after count,.evaluated (.normal _) =>
    .read fun h => verify (h.extra.localX = some (num n) ∧ h.extra.globalX = some (text after) ∧
      h.extra.calls = count)
  | _,_ => .blocked "unexpected eval result"

theorem observe_eq (p c h) : store (observe p c) h = EvalArguments.observe h p c := by
  cases c with
  | typeError => cases p <;> rfl
  | evaluated outcome =>
    cases outcome with
    | normal v =>
      cases p with
      | abrupt => rfl
      | scope | first => exact verify_eq _ _
      | empty => cases v with
        | object | symbol => rfl
        | primitive x => cases x <;> rfl
      | exhausted => cases v with
        | object | symbol => rfl
        | primitive x => cases x with
          | undef => exact verify_eq _ _
          | _ => rfl
    | thrown v =>
      cases p with
      | abrupt => cases v with
        | object i => exact caught_eq i h
        | primitive | symbol => rfl
      | _ => rfl
    | _ => cases p <;> rfl

def run (strict : Bool) (p : EvalArguments.Program) : Code Store Unit :=
  (invoke strict p).bind (observe p)

theorem run_iff :
    Trace (run strict p) (EvalArguments.start strict p.env) () z ↔ EvalArguments.Runs strict p z := by
  rw [run,bind_iff,EvalArguments.Runs]
  apply exists_congr
  intro c
  apply exists_congr
  intro h
  apply and_congr (enter_iff (implemented p) modeled)
  rw [Trace,store_trace,observe_eq]

end JsProof.Test262.EvalArgumentsComposition
