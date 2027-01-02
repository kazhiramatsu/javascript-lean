import FlowEvalStrictnessEnter
import Test262EvalStrictnessCheck

/-!
The outer catch writes the thrown object to err and fetches the saved
value again before checking its inherited constructor. The strict
assignment case checks the same constructor directly.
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
open EvalStrictness (UnitBody readBody start reference throwMissing ctor errWorld afterBlock caught
    Increment Scenario)


def examine (v : V) : Code State Unit :=
  .read fun s => fetch (EvalStrictness.inherited v s) fun actual =>
    insist (Properties.same actual (.object ctor)) (.done ())

theorem examine_iff : Trace (examine v) s () t ↔
    EvalStrictness.inherited v s = some (.object ctor) ∧ t = s := by
  rw [Trace,trace_iff,examine,effect]
  cases EvalStrictness.inherited v s with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | some actual =>
    rw [fetch,Option.some.injEq]
    have eq := Properties.same_iff actual (.object ctor)
    cases good : Properties.same actual (.object ctor) with
    | false =>
      constructor
      · intro h;cases h
      · intro h
        have hit := eq.mpr h.1
        rw [good] at hit
        cases hit
    | true =>
      constructor
      · intro h
        cases h
        exact ⟨eq.mp good,rfl⟩
      · rintro ⟨_,rfl⟩;rfl

def save (v : V) : Code State Unit := globals.lift id (overwrite "err" v)

theorem save_eq (v : V) (s : State) :
    store (save v) s = EvalStrictness.saveCaught s v := by
  rw [save,lift_store,overwrite_eq,EvalStrictness.saveCaught]
  dsimp only [globals,projection]
  cases AnnexEval.overwrite s.globals "err" v <;> rfl

def handler : Code State Unit :=
  readF.bind fun
  | .thrown e => (save e).bind fun _ => (readGlobal "err").bind examine
  | _ => .blocked "global f unexpectedly available"

theorem handler_eq : store handler afterBlock = some caught := by
  obtain ⟨_,raised,saved,_,_,desc⟩ := EvalStrictness.unbound
  have read : effect (readGlobal "err") caught = some ((reference afterBlock).1,caught) := by
    rw [readGlobal_eq,AnnexEval.own,desc]
    rfl
  rw [handler,store_continue ((readF_eq afterBlock).trans raised)]
  dsimp only [throwMissing]
  rw [store_prefix ((save_eq _ _).trans saved),store_continue read]
  rfl

def privateStart := globals.lift id (declare (key "err") false)

theorem private_start : store privateStart start = some errWorld := rfl

theorem stable (hit : Trace handler afterBlock () t) :
    t = caught ∧ t.globals.own (key "f") = none ∧
    t.globals.own (key "err") = some (.data (reference afterBlock).1 true true false) := by
  have eq := Option.some.inj ((store_trace.mp hit).symm.trans handler_eq)
  subst t
  exact ⟨rfl,EvalStrictness.unbound.2.2.2.2⟩

end JsProof.Test262.EvalStrictnessComposition
