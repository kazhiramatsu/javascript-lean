import FlowEvalStrictnessReference
import Test262EvalStrictnessInner

/-!
Indirect non-strict eval carries the counted global from one string
to the next. The three prefixes affect distinct parts of the state.
The small successor table is related to binary64 addition on every
successful transition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalStrictnessComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str)
open EvalResult (Site)
open AnnexEval (State)
open EvalStrictness (Place)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff globals functions lift_store
    readGlobal readGlobal_eq declare declare_eq overwrite overwrite_eq)
variable {s t u : State} {caller direct strict flag : Bool} {site : Site} {text : Text}
  {v : V} {c : EvalResult.Completion} {pos : Place}


open EvalStrictness (Before)
def before : Before → Code State Unit
  | .reserved => globals.lift id (declare (key "static") true)
  | .objectEnv => (functions.lift id
      (GeneratorMetaComposition.fresh .plain {prototype := some 0})).bind fun _ => .done ()
  | .missing => (assign false).bind fun
    | .normal _ => .done ()
    | _ => .blocked "assignment failed"

theorem before_eq (first : Before) (s : State) :
    store (before first) s = EvalStrictness.stepBefore s first := by
  cases first with
  | reserved =>
    rw [before,lift_store,declare_eq,EvalStrictness.stepBefore]
    dsimp only [globals,projection]
    cases LexicalDynamic.declare s.globals (key "static") true <;> rfl
  | objectEnv => rfl
  | missing =>
    rw [before,store_bind,assign_eq,EvalStrictness.stepBefore]
    cases EvalStrictness.unresolvable s false with
    | none => rfl
    | some pair =>
      obtain ⟨c,t⟩ := pair
      cases c <;> rfl

def successor (old : Values.Number) : Code State V :=
  fetch (EvalStrictness.next old) fun n => .done (.primitive (.number n))

theorem successor_exact {old} (hit : Trace (successor old) s v t) :
    ∃ n, Compound.BinaryArithmetic.sum old (.ofNat 1) = some n ∧
      v = .primitive (.number n) ∧ t = s := by
  rw [successor] at hit
  cases eq : EvalStrictness.next old with
  | none =>
    rw [eq,Trace,trace_iff] at hit
    cases hit
  | some n =>
    rw [eq] at hit
    obtain ⟨rfl,rfl⟩ := done_iff.mp hit
    exact ⟨_,EvalStrictness.next_exact eq,rfl,rfl⟩

def addOne : Code State EvalResult.Completion :=
  (readGlobal "count").bind fun
  | .primitive (.number old) => (successor old).bind fun v =>
    (globals.lift id (overwrite "count" v)).bind fun _ => .done (.normal v)
  | _ => .blocked "missing numeric counter"

theorem add_eq (s : State) : effect addOne s = EvalStrictness.addOne s := by
  rw [addOne,sequence,readGlobal_eq,EvalStrictness.addOne]
  cases AnnexEval.own s.globals "count" with
  | none => rfl
  | some v =>
    cases v with
    | object | symbol => rfl
    | primitive d =>
      cases d with
      | number old =>
        dsimp only [Option.map,Option.bind,Bind.bind,successor]
        cases EvalStrictness.next old with
        | none => rfl
        | some n =>
          dsimp only [fetch,Flow.Plan.bind,Option.bind,Bind.bind]
          rw [resume,lift_store,overwrite_eq]
          dsimp only [globals,projection]
          cases AnnexEval.overwrite s.globals "count" (.primitive (.number n)) <;> rfl
      | _ => rfl

def increment (first : Before) : Code State EvalResult.Completion :=
  (before first).bind fun _ => addOne

theorem increment_eq (first : Before) (s : State) :
    effect (increment first) s = (EvalStrictness.stepBefore s first >>= EvalStrictness.addOne) := by
  rw [increment,resume,before_eq]
  cases EvalStrictness.stepBefore s first with
  | none => rfl
  | some t => exact add_eq t

end JsProof.Test262.EvalStrictnessComposition
