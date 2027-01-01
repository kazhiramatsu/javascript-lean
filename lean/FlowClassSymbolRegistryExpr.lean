import FlowClassSymbolRegistryCall

/-! Evaluating a callee reads its realm before the argument. A failed
    argument bypasses the call without dropping earlier effects. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 13000
namespace JsProof.Test262.SymbolRegistryScript.RegistryFlow
open Values (Text)
open Symbols
open BigIntMethod (Origin Visits)
open BoxedMethod.MethodFlow (fire dispatches)
open Flow.Linear (effect sequence fetch insist machine isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

def next (p : Code Result) (k : V → Code Result) : Code Result :=
  p.bind fun
  | .error e => .done (.error e)
  | .ok v => k v

theorem next_effect {p : Code Result} {k : V → Code Result} {s : State} {a : Option Output}
    {f : State → V → Option Output} (first : effect p s = a)
    (later : ∀ t v, effect (k v) t = f t v) :
    effect (next p k) s = (a >>= fun answer => resume answer f) := by
  rw [next,sequence,first]
  cases a with
  | none => rfl
  | some pair =>
    obtain ⟨out,t⟩ := pair
    cases out with
    | error => rfl
    | ok v => exact later t v

def expr : Expr → Code Result
  | .literal v => .done (.ok v)
  | .localVar x => .read fun s =>
    fetch (s.env.find? (fun e => e.1 == x)) fun p => .done (.ok p.2)
  | .typeOf x => next (expr x) fun v =>
    .done (.ok (.primitive (.text (Assignments.ascii v.typeOf))))
  | .box x => next (expr x) fun
    | .token a => .done (.ok (.wrapped a))
    | _ => .blocked "not a symbol primitive"
  | .description x => next (expr x) description
  | .invoke r m x => (callee r m).bind fun _ => next (expr x) (call r m)

theorem expr_effect (x s) : effect (expr x) s = eval s x := by
  induction x with
  | literal => rfl
  | localVar x =>
    rw [expr,effect,eval]
    cases s.env.find? (fun e => e.1 == x) <;> rfl
  | typeOf x ih => rw [expr,eval]; exact next_effect ih (fun _ _ => rfl)
  | box x ih =>
    rw [expr,eval]
    apply next_effect ih
    intro t v
    cases v <;> rfl
  | description x ih => rw [expr,eval]; exact next_effect ih (fun t v => description_effect v t)
  | invoke r m x ih =>
    rw [expr,sequence,callee_effect,eval]
    exact next_effect ih (fun t v => call_effect r m v t)

theorem failed_argument {x s e t} (r m)
    (abrupt : Flow.Runs machine (expr x) s (.error e) t) :
    Flow.Runs machine (expr (.invoke r m x)) s (.error e) t := by
  rw [Flow.Linear.runs_iff,expr_effect]
  rw [Flow.Linear.runs_iff,expr_effect] at abrupt
  exact abrupt_argument abrupt

end JsProof.Test262.SymbolRegistryScript.RegistryFlow
