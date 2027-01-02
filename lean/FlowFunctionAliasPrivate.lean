import FlowFunctionAliasSlot

/-!
Named function expressions capture their private name and never create
a global of that name. A changed argument can feed a replacement object.
Both observations of the surrounding global are executed in order.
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

open FunctionAlias.PrivateName (Kind captured realm absent)

def privateBody (strict : Bool) (k : FunctionAlias.PrivateName.Kind) : Compiled State :=
  result fun i =>
    let f := captured strict k
    fetch (match k with
      | .constant n => some (num n)
      | _ => f.get "arg") fun x =>
      (put i "prop" x).bind fun _ =>
        match k with
        | .replacement =>
          fetch (f.get "arg") fun a => fetch (LexicalInit.plusOne a) fun w =>
          fetch ((f.assign "arg" w).get "arg") fun v =>
            (fresh {prototype := some 0,properties := [(key "feat",.fresh v)]}).bind fun j =>
              .done (.returned (.object j))
        | _ => .done (.normal (some x))

theorem privateBody_eq (strict k) :
    Models (FunctionAlias.PrivateName.body strict k) (privateBody strict k) := by
  apply result_eq
  intro i h
  dsimp only
  cases k with
  | constant n =>
    dsimp only [fetch]
    rw [resume,put_eq]; rfl
  | parameter n =>
    apply lookup_eq; intro v
    rw [resume,put_eq]; rfl
  | replacement =>
    apply lookup_eq; intro v
    rw [resume,put_eq]
    apply continue_eq; intro t
    apply lookup_eq; intro a
    apply lookup_eq; intro next
    apply lookup_eq; intro feat
    rw [sequence,fresh_eq];rfl

def hidden : Code World V := .read fun h =>
  insist (h.extra.globals.own (key "__func")).isNone (.done (str "undefined"))

theorem hidden_eq (h : World) : effect hidden h = (absent h).map (fun a => (a,h)) := by
  rw [hidden,effect,absent]
  cases (h.extra.globals.own (key "__func")).isNone <;> rfl

def expression (strict : Bool) (k : FunctionAlias.PrivateName.Kind) : Code World (List V) :=
  hidden.bind fun a => inspect (privateBody strict k) fun i =>
    (read i "prop").bind fun x => hidden.bind fun b =>
      match k with
      | .replacement => (read i "feat").bind fun feat => .done [a,x,feat,b]
      | _ => .done [a,x,b]

theorem expression_eq (strict k) :
    answer (expression strict k) (realm k) = FunctionAlias.PrivateName.run strict k := by
  rw [expression,peeking (hidden_eq ..),FunctionAlias.PrivateName.run]
  apply continue_eq; intro a
  rw [inspect_eq (privateBody_eq strict k)]
  apply continue_eq; rintro ⟨out,h⟩
  cases out with
  | normal v =>
    cases v with
    | object i =>
      dsimp only
      rw [peeking (read_eq ..)]; apply continue_eq; intro x
      rw [peeking (hidden_eq ..)]; apply continue_eq; intro b
      cases k with
      | replacement => dsimp only; rw [peeking (read_eq ..)]; rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

end JsProof.Test262.FunctionAliasComposition
