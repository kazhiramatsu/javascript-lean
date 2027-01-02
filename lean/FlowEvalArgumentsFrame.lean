import FlowEvalArgumentsSpread

/-!
Resolve the free argument before entering eval. An unbound name allocates its exception in the caller. The accepted direct body writes the nearest x cell.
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

def forgotten : Arg Frame := .read fun h =>
  match h.extra.unresolved with
  | some v => .done (.normal [v])
  | none =>
    let (id,t) := h.allocate {prototype := some 17}
    .write t (.done (.throwValue (.object id)))

theorem forgotten_eq (h) : effect forgotten h =
    Objects.CallSequence.single EvalArguments.forgotten h := by
  rw [forgotten,effect,Objects.CallSequence.single,EvalArguments.forgotten]
  cases h.extra.unresolved <;> rfl

def tokens : EvalArguments.Program → List (Arg Frame)
  | .first x y _ => [single x,single y]
  | .abrupt => [forgotten]
  | .empty => []
  | .exhausted _ => [spread []]
  | .scope inputs .. => forms inputs

theorem implemented (p : EvalArguments.Program) : Models (tokens p) p.args := by
  cases p with
  | first x y _ => exact .cons (single_eq x) (.cons (single_eq y) .nil)
  | abrupt => exact .cons forgotten_eq .nil
  | empty => exact .nil
  | exhausted => exact .cons (spread_eq []) .nil
  | scope a _ _ _ _ _ => exact forms_eq a

def emit : EvalTransfer.Compiler EvalResult.Code Store := fun direct _ code =>
  insist direct <| match code with
  | .store .varX n => .read fun h =>
    match h.extra.localX,h.extra.globalX with
    | some _,_ =>
      .write {h with extra := {h.extra with localX := some (num n)}} (.done (.normal (num n)))
    | none,some _ =>
      .write {h with extra := {h.extra with globalX := some (num n)}} (.done (.normal (num n)))
    | none,none => .blocked "no x binding"
  | _ => .blocked "unsupported eval body"

theorem modeled : EvalTransfer.Models EvalArguments.engine emit := by
  intro direct strict code h
  cases direct with
  | false => rfl
  | true =>
    cases code with
    | store key n =>
      cases key with
      | varY => rfl
      | varX =>
        dsimp only [emit,insist,EvalArguments.engine,EvalArguments.evaluate,
          guard,Bind.bind,Option.bind,Pure.pure,EvalArguments.update]
        rw [ite_eq_left rfl,effect]
        cases h.extra.localX <;> cases h.extra.globalX <;> rfl
    | _ => rfl

def invoke (strict : Bool) (p : EvalArguments.Program) : Code Store Answer :=
  enter EvalArguments.engine emit true strict (tokens p)

theorem invoke_eq (strict p) :
    effect (invoke strict p) (EvalArguments.start strict p.env) = EvalArguments.invoke strict p :=
  enter_eq (implemented p) modeled ..

end JsProof.Test262.EvalArgumentsComposition
