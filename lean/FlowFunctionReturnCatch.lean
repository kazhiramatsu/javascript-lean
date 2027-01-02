import FlowFunctionReturnDispatch

/-!
Observation after construction. A ReferenceError goes through the ordinary
prototype traversal. Constructor TypeError was already classified on the
exceptional path. Successful eval has an additional id-field postcondition.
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

open FunctionReturn.Factory (Route realm)

def completed (strict : Bool) (r : Route) := inspect (factory strict r) fun i => read i "id"

theorem completed_eq (strict r) :
    answer (completed strict r) realm = FunctionReturn.Factory.completed strict r := by
  rw [completed,inspect_eq (factory_eq strict r),FunctionReturn.Factory.completed,
    FunctionReturn.Factory.run]
  apply continue_eq
  rintro ⟨c,h⟩
  cases c with
  | normal v =>
    cases v with
    | object i => exact seeing (read_eq ..)
    | _ => rfl
  | _ => rfl

def caught (strict : Bool) (r : Route) : Code World Bool :=
  (create (factory strict r)).bind fun
  | .normal _ => .done false
  | .typeError => .done true
  | .throwValue (.object ex) => (contains ex 8).bind fun b => .done (!b)
  | _ => .blocked "expected error object"

theorem caught_eq (strict r) : answer (caught strict r) realm = FunctionReturn.Factory.caught strict r := by
  rw [caught,after,create_eq (factory_eq strict r),FunctionReturn.Factory.caught,
    FunctionReturn.Factory.run]
  apply continue_eq
  rintro ⟨c,h⟩
  cases c with
  | throwValue v =>
    cases v with
    | object i =>
      dsimp only
      rw [peeking (contains_eq ..)]; rfl
    | _ => rfl
  | _ => rfl

theorem before_eval (strict s) :
    ∃ t, Trace (create (factory strict (.beforeEval s))) realm (.throwValue (.object 10)) t ∧
      t.extra.evalCount = 0 ∧ Trace (read 9 "id") t (num 0) t ∧
      Trace (caught strict (.beforeEval s)) realm true t := by
  have fact := FunctionReturn.Factory.before_eval strict s
  let t := FunctionReturn.Factory.faulted (FunctionReturn.Factory.first FunctionReturn.Factory.receiver)
  have ran : Trace (create (factory strict (.beforeEval s))) realm (.throwValue (.object 10)) t :=
    trace_iff.mpr ((create_eq (factory_eq strict _) _).trans fact.1)
  refine ⟨t,ran,fact.2.2.2.2,?_,?_⟩
  · rw [Trace,trace_iff,read_eq]
    exact congrArg (Option.map (fun v => (v,t))) fact.2.2.2.1
  · apply bind_iff.mpr
    refine ⟨_,_,ran,?_⟩
    have parent : Objects.Lineage.contains t 10 8 = some false := fact.2.2.1
    refine bind_iff.mpr ⟨false,t,?_,done_iff.mpr ⟨rfl,rfl⟩⟩
    rw [Trace,trace_iff,contains_eq,parent];rfl

theorem direct_strict (s) :
    ∃ t, Trace (create (factory true (.direct s))) realm (.throwValue (.object 12)) t ∧
      t.extra.evalCount = 1 ∧ Trace (read 9 "id") t (num 0) t ∧
      ¬ ∃ v u, Trace (completed true (.direct s)) realm v u := by
  have fact := FunctionReturn.Factory.strict_eval s
  let t := FunctionReturn.Factory.faulted
    (FunctionReturn.Factory.evaluate (enter true [] [])
      (FunctionReturn.Factory.first FunctionReturn.Factory.receiver) (.primitive (.text s))).2
  refine ⟨t,trace_iff.mpr ((create_eq (factory_eq true _) _).trans fact.1),fact.2.2.2,?_,?_⟩
  · rw [Trace,trace_iff,read_eq]
    exact congrArg (Option.map (fun v => (v,t))) fact.2.2.1
  · rintro ⟨v,u,ran⟩
    have got := answer_iff.mpr ⟨u,ran⟩
    rw [completed_eq,(FunctionReturn.Factory.obtained true 0 s).2.2.2] at got
    cases got

end JsProof.Test262.FunctionReturnComposition
