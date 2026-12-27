import Test262RegExpExecHandler
import Test262StringIterationError

/-! Constructor identity is checked on the heap after the abrupt
completion. Resuming the completed generator never re-enters exec. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpExecError
open Objects
open RegExpActions
open StringScripts (World)
open StringIterationError (matchesError Observed observed)

structure Program where
  input : Input
  change : Change Body
  harness : Bool
  deriving Lean.ToExpr

abbrev Answer := Objects.Completion (Option ObjectId)

def erase : Answer → Objects.Completion Strings.Iteration.Cursor
  | .typeError => .typeError
  | .throwValue e => .throwValue e
  | .normal _ => .normal .completed

def execute (p : Program) : Option World := do
  let handler ← install p.input.create p.change
  let (answer,t) ← resume p.input handler evaluate .active
  matchesError p.harness t (erase answer)

def check (p : Program) := Strings.allowed p.input.subject && (execute p).isSome

def Verified (p : Program) :=
  Created p.input ∧ ∃ handler answer t u, Installed p.input.create p.change handler ∧
    Resumed p.input handler evaluate .active (answer,t) ∧
    Observed p.harness t (erase answer) u ∧
    RegExpExec.Requested (operations handler evaluate) p.input.request u
      (RegExpExec.continuation p.input.request answer) (.normal none,u)

theorem closed {answer : Answer} (error : Observed harness t (erase answer) u)
    (ops : RegExpExec.Ops StringScripts.State) (q : RegExpExec.Request) :
    RegExpExec.Requested ops q u (RegExpExec.continuation q answer) (.normal none,u) := by
  cases answer with
  | normal => cases error
  | throwValue | typeError => exact .completed

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨valid,ran⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨created valid,?_⟩
  cases hit : execute p with
  | none => rw [hit] at ran;cases ran
  | some u =>
    obtain ⟨handler,built,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨answer,t⟩,step,err⟩ := Assign.bind_some_iff.mp rest
    exact ⟨handler,answer,t,u,installed built,resumed step,observed err,closed (observed err) _ _⟩

end JsProof.Test262.RegExpExecError
