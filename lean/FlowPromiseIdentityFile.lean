import FlowPromiseIdentityDelivery
import FlowPromiseIdentityDirect
import FlowLinearObserve
import FlowTraceFile
import Test262PromiseIdentity

/-! The source identity assertion is checked between the synchronous
lookup and delivery. A failed assertion has no trace to a host verdict. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseIdentityComposition
open PromiseIdentity
open Objects (ObjectId Key)
open PromiseLift (Val Heap target native builtin thenKey ctorKey initialArg otherArg log)
open PromiseLiftComposition (access access_eq)
open Flow.Linear
open Flow.Linear.Query (eval)

def runIdentity (x : Owner) (same : Bool) : Query.Op Observation :=
  (isolate (initial true) (prepare x)).bind fun ready =>
    insist (matchesIdentity same ready.1) <|
      (isolate ready.2 (drainOne ready.1)).bind fun delivered =>
        .done (.identity ready.1 delivered.1)

theorem identity_eq (x : Owner) (same : Bool) :
    eval (runIdentity x same) = (File.identity x same).run := by
  rw [runIdentity,Query.bind,Query.run,prepare_eq,File.run]
  cases launch x with
  | none => rfl
  | some s =>
    dsimp only [Option.bind_eq_bind,Option.bind,Option.map,paired]
    cases matchesIdentity same s with
    | false => rfl
    | true =>
      rw [insist,ite_eq_left rfl,Query.bind,Query.run,drain_eq]
      cases drain s <;> rfl

def runFile : File → Query.Op Observation
  | .identity x same => runIdentity x same
  | .contexts code =>
    (isolate (initial true) (Flow.Series.compile context code)).bind fun out =>
      insist (!code.isEmpty) (.done (.contexts out.2))
  | .custom body tests =>
    (direct body).bind fun out =>
      insist (!tests.isEmpty) <|
        observe (tests.map fun c _ => c.holds out.1) (.done (.custom out.1 out.2))

theorem run_eq (f : File) : eval (runFile f) = f.run := by
  cases f with
  | identity x same => exact identity_eq x same
  | contexts code =>
    rw [runFile,Query.bind,Query.run,store_effect,contexts_eq,File.run]
    cases contexts (initial true) code <;> cases code.isEmpty <;> rfl
  | custom body tests =>
    rw [runFile,Query.bind,direct_eq,File.run]
    rcases called body with _|⟨s,h⟩
    · rfl
    dsimp only [Option.bind_eq_bind,Option.bind,guarded,claims]
    cases tests.isEmpty with
    | true => rfl
    | false =>
      rw [insist,ite_eq_left (show (!false) = true by rfl),Query.eval,observe_eq,List.all_map]
      change Option.map Prod.fst (if tests.all (Claim.holds s) then
        some (Observation.custom s h,()) else none) = _
      cases tests.all (Claim.holds s) <;> rfl

def Executed (f : File) (o : Observation) :=
  Flow.VM.Trace expansion (Flow.VM.start (runFile f) ()) (Flow.VM.start (.done o) ())

theorem executed_iff (f : File) (o : Observation) : Executed f o ↔ f.Execution o := by
  rw [Executed,Query.trace,run_eq,File.run_iff]

def Trace (f : File) (o : Observation) :=
  Executed f o ∧ o.heap.extra.ledger.queue = [] ∧ o.heap.extra.ledger.unhandled = []

theorem trace_iff (f : File) (o : Observation) : Trace f o ↔ f.Success o := by
  rw [Trace,executed_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.execution,h.queue,h.clean⟩⟩

theorem check_iff (f : File) : f.check = true ↔ ∃ o, Trace f o := by
  rw [File.check_iff]
  exact ⟨fun ⟨o,h⟩ => ⟨o,(trace_iff ..).mpr h⟩,fun ⟨o,h⟩ => ⟨o,(trace_iff ..).mp h⟩⟩

def Pass := TraceFile.Pass lexAll parse Trace

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ PromiseIdentity.Pass strict effective := TraceFile.transport trace_iff

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f)
    (ok : f.check = true) (strict : Bool) : Pass strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (check_iff f) ok strict

end JsProof.Test262.PromiseIdentityComposition
