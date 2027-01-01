import FlowPromiseFollowDispatch
import FlowLinearQueryChecks
import FlowTraceFile
import Test262PromiseFollow

/-! Post-call comparisons observe the exact argument object, receiver,
counter, completion and pending ledger from the call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseFollowComposition
open PromiseFollow
open Objects (ObjectId Key)
open GeneratorMeta (Store key)
open Flow.Linear
open Flow.Linear.Query (eval)

def operand (strict : Bool) (s : Setup) (t : PromiseFollow.Result) : Term → Query.Op V
  | .argsLength => fetch t.args fun id => fetch (t.world.data id (key "length")) .done
  | .arg => fetch t.args fun id => fetch (t.world.data id (key "0")) .done
  | x => fetch (x.read strict s t) .done

theorem operand_eq (strict : Bool) (s : Setup) (t : PromiseFollow.Result) (x : Term) :
    eval (operand strict s t x) = x.read strict s t := by
  cases x with
  | argsLength | arg =>
    rw [operand,Query.lookup,Term.read]
    cases t.args with
    | none => rfl
    | some => exact Query.read _
  | _ => rfl

def observeOne (strict : Bool) (s : Setup) (t : PromiseFollow.Result) (c : Check) :=
  Query.compare (operand strict s t c.left) (operand strict s t c.right) Properties.same

theorem observe_iff (strict : Bool) (s : Setup) (t : PromiseFollow.Result) (c : Check) :
    eval (observeOne strict s t c) = some () ↔ c.holds strict s t = true := by
  rw [observeOne,Query.compare_iff,operand_eq,operand_eq]; rfl

def inspect (strict : Bool) (p : PromiseFollow.Program) (o : Outcome) : Query.Op Unit :=
  insist (p.catches || !p.checks.isEmpty) <| insist (succeeds p.catches o.result.answer) <|
    (Flow.Series.compile (observeOne strict p.start o.result) p.checks).bind fun _ =>
      insist o.result.memory.tasks.queue.isEmpty <|
        insist o.result.memory.tasks.unhandled.isEmpty (.done ())

theorem inspect_iff (strict : Bool) (p : PromiseFollow.Program) (o : Outcome) :
    eval (inspect strict p o) = some () ↔ p.accepts strict o = true := by
  rw [inspect,Query.require_iff,Query.require_iff,Query.then_iff,Query.every (observe_iff strict p.start o.result),
    Query.require_iff,Query.require_iff,PromiseFollow.Program.accepts]
  simp only [Bool.and_eq_true,and_assoc,show eval (.done ()) = some () by rfl,and_true]

def Trace (strict : Bool) (p : PromiseFollow.Program) (o : Outcome) :=
  Flow.VM.Trace expansion (Flow.VM.start (runProgram strict p) ()) (Flow.VM.start (.done o) ()) ∧
    Flow.VM.Trace expansion (Flow.VM.start (inspect strict p o) ()) (Flow.VM.start (.done ()) ())

theorem trace_iff (strict : Bool) (p : PromiseFollow.Program) (o : Outcome) :
    Trace strict p o ↔ Success strict p o := by
  rw [Trace,program_iff,Query.trace,inspect_iff]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.steps,h.claims⟩⟩

theorem Trace.post {strict : Bool} {p : PromiseFollow.Program} {o : Outcome}
    (tr : Trace strict p o) : PromiseFollow.Post strict p o := ((trace_iff ..).mp tr).post

theorem check_iff (p : PromiseFollow.Program) :
    check p = true ↔ ∀ strict, ∃ o, Trace strict p o := by
  rw [PromiseFollow.check_iff]
  constructor
  · intro ok b
    obtain ⟨t,h⟩ := ok b
    exact ⟨t,(trace_iff ..).mpr h⟩
  · intro ok b
    obtain ⟨t,h⟩ := ok b
    exact ⟨t,(trace_iff ..).mp h⟩

def Pass (strict : Bool) := TraceFile.Pass lexAll parse (Trace strict) strict

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ PromiseFollow.Pass strict effective :=
  TraceFile.transport (trace_iff strict)

theorem pass {src header body : String} {ts : Tokens} {p : PromiseFollow.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨o,ran⟩ := (check_iff p).mp ok strict
  exact ⟨ts,p,o,lexedWith lexAll bind comment tokens strict,parsed,ran⟩

end JsProof.Test262.PromiseFollowComposition
