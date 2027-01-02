import FlowFunctionReturnWorld

/-!
The two forms of explicit return. A skipped suffix can be any statement.
Returning a replacement object keeps the original receiver's first write
in the poststate, even though subsequent reads use the new identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionReturnComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Calls Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (World State Frame Closure Mode Env enter reject setup readAt putAt)
variable {A B : Type} {h t u : World} {i j : ObjectId} {x y : V}
  {strict : Bool} {p : FunctionReturn.Program}
open EvalBaseComposition (fresh fresh_eq Models Compiled)
open FunctionNew.Base (Body returned)
open FunctionNewComposition (ordinary ordinary_eq contains contains_eq)
variable {source : Body State} {impl : Compiled State}

open ReturnFlowComposition (follow follow_eq)

def assign (i : ObjectId) (name : String) (x : V) : Statement :=
  (put i name x).bind fun _ => .done (.normal (some x))

theorem assign_eq (i k x h) : effect (assign i k x) h = FunctionReturn.write i k x h := by
  rw [assign,resume,put_eq,FunctionReturn.write]; rfl

def stop (strict : Bool) (x y : V) (d : Values.Datum) : Compiled State :=
  let f := enter strict ["arg"] [x,y]
  result fun i =>
    follow (follow (assign i "foo" ((f.get "arg").getD .undef))
      (.done (.returned (.primitive d)))) (assign i "bar" (f.argument 1))

theorem stopped (strict x y d) :
    Models (FunctionReturn.stop strict x y d) (stop strict x y d) := by
  apply result_eq
  intro i h
  exact follow_eq (follow_eq (assign_eq i _ _) (fun _ => rfl)) (assign_eq i _ _) h

def literal (f : Frame) (v : V) : Statement :=
  (fresh {prototype := some 0,properties := [(key "second",.fresh v)]}).bind fun j =>
    fetch ((f.assign "__obj" (.object j)).get "__obj") fun obj => .done (.returned obj)

theorem literal_eq (f v h) : effect (literal f v) h = FunctionReturn.literalReturn f v h := by
  rw [literal,sequence,fresh_eq,FunctionReturn.literalReturn]
  dsimp only [Bind.bind,Option.bind]
  exact Flow.Linear.lookup _ _ _

def replacement (strict : Bool) (x y : V) : Compiled State :=
  let f := enter strict ["arg1","arg2"] [x,y]
  result fun i => follow (assign i "first" ((f.get "arg1").getD .undef))
    (literal f ((f.get "arg2").getD .undef))

theorem replaced (strict x y) :
    Models (FunctionReturn.replacement strict x y) (replacement strict x y) := by
  apply result_eq
  intro i h
  exact follow_eq (assign_eq i _ _) (literal_eq _ _) h

def inspect (impl : Compiled State) (k : ObjectId → Code World A) : Code World A :=
  (create impl).bind fun
  | .normal (.object i) => k i
  | _ => .blocked "constructor did not complete with an object"

theorem inspect_eq (m : Models source impl) (h : World) (k : ObjectId → Code World A) :
    answer (inspect impl k) h = (do
      let (.normal (.object i),t) ← FunctionReturn.create h source | none
      answer (k i) t) := by
  rw [inspect,after,create_eq m]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r with
  | normal v => cases v <;> rfl
  | _ => rfl

def pair (impl : Compiled State) (a b : String) : Code World (V × V) :=
  inspect impl fun i => (read i a).bind fun first =>
    (read i b).bind fun second => .done (first,second)

theorem pair_eq (m : Models source impl) (n a b) :
    answer (pair impl a b) (setup "__func" n) = FunctionReturn.probe n source a b := by
  rw [pair,inspect_eq m,FunctionReturn.probe]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r with
  | normal v =>
    cases v with
    | object i =>
      dsimp only [FunctionReturn.parts]
      rw [peeking (read_eq ..)]
      apply continue_eq; intro value
      rw [peeking (read_eq ..)]; rfl
    | _ => rfl
  | _ => rfl

theorem replacement_heap (strict x y) :
    Trace (create (replacement strict x y)) (setup "__func" 2) (.normal (.object 7))
      (FunctionReturn.discarded x y) ∧
    Trace (read 6 "first") (FunctionReturn.discarded x y) x (FunctionReturn.discarded x y) := by
  have fact := FunctionReturn.replaces strict x y
  constructor
  · rw [Trace,trace_iff,create_eq (replaced strict x y)]
    exact fact.1
  · rw [Trace,trace_iff,read_eq,fact.2.1]; rfl

end JsProof.Test262.FunctionReturnComposition
