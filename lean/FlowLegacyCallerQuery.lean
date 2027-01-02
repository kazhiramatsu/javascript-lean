import FlowAnnexIterationPull
import FlowLinearIsolate
import Test262LegacyCaller

/-!
Read the active arguments object before querying the host.
The argument getter and the host lookup are distinct actions.
A strict activation throws in the former, without touching the
host, even when an extension is available.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LegacyCallerComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ArgumentProbes (activation arg fn invoke)
open LegacyCaller (Host Form Answer Role Receiver parseProgram check)
abbrev World := LegacyCaller.Trace
abbrev Script := LegacyCaller.Program
variable {host : Host} {strict helper : Bool} {p : Script} {s t : World}

def callee (s : DescriptorScripts.Store) :=
  AnnexIteration.read invoke arg ArgumentScripts.calleeKey (.object arg) s.nodes.length

theorem callee_eq (strict : Bool) :
    effect (callee (activation strict [])) (activation strict []) =
      some ((if strict then .typeError else .normal (.object fn)),activation strict []) := by
  rw [callee,AnnexIteration.read_eq]
  cases strict
  · exact ArgumentProbes.callee_sloppy []
  · exact ArgumentProbes.callee_strict []

def tick (host : Host) : Code World Answer :=
  .read fun s =>
    .write {s with reads := s.reads + 1} (.done (host.caller s.stack .inner))

def query (host : Host) (strict : Bool) : Code World Answer :=
  let h := activation strict []
  (isolate h (callee h)).bind fun result =>
    match result.1 with
    | .normal (.object f) => if f == fn then tick host else .done .typeError
    | _ => .done .typeError

theorem query_eq (host strict s) :
    effect (query host strict) s =
      if strict then some (.typeError,s)
      else some (host.caller s.stack .inner,{s with reads := s.reads + 1}) := by
  unfold query
  rw [sequence,isolate_eq,callee_eq]
  cases strict <;> rfl

theorem same_stack (pair : s.stack = [.inner,.outer]) :
    Trace (query host strict) s (LegacyCaller.query host strict)
      (if strict then s else {s with reads := s.reads + 1}) := by
  rw [Trace,trace_iff,query_eq,pair,LegacyCaller.query]
  cases strict
  · rw [ArgumentProbes.callee_sloppy]; rfl
  · rw [ArgumentProbes.callee_strict]; rfl

end JsProof.Test262.LegacyCallerComposition
