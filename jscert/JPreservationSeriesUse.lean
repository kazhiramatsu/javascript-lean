import JPreservationSeriesExamples
import JPreservationEquivalence

/-! Closed script examples. Both sides of the reordering theorem have a
    correct input tree. The first side has an actual unique outcome.
    The second side has no finite execution proof for any result. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Series
open Concrete Total Window Control Sequence Global
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {l v k w : T}

theorem carry (cfg : Input) (strict guard jump : Bool)
    (value : Literal l v) (out : Out) :
    Execution.Derives cfg (.javascript (valueFile strict guard jump value) out) ↔
      guard = false ∧ out.val = normalOut F.state_initial_0.val v :=
  value_iff (execution_projects cfg) strict guard jump value out

theorem raise_first (cfg : Input) (strict guard jump : Bool)
    (value : Literal l v) (error : Literal k w) (out : Out) :
    Execution.Derives cfg (.javascript (earlyFile strict guard jump value error) out) ↔
      out.val = done F.state_initial_0.val (result "throw" w) :=
  early_iff (execution_projects cfg) strict guard jump value error out

theorem raise_last (cfg : Input) (strict guard jump : Bool)
    (value : Literal l v) (error : Literal k w) (out : Out) :
    Execution.Derives cfg (.javascript (lateFile strict guard jump value error) out) ↔
      guard = false ∧ out.val = done F.state_initial_0.val (result "throw" w) :=
  late_iff (execution_projects cfg) strict guard jump value error out

theorem moved_throw (cfg : Input) (strict jump : Bool) (value : Literal l v) (error : Literal k w) :
    let first := earlyFile strict true jump value error
    let last := lateFile strict true jump value error
    (∃ out, Execution.Derives cfg (.javascript first out) ∧
      Certified (.javascript first out) F.state_initial_0.val (entry strict).val
        F.state_initial_0.val (result "throw" w) ∧
      ∀ other, Execution.Derives cfg (.javascript first other) → other = out) ∧
    (∀ out, InputOK (.javascript last out) ∧ ¬Execution.Derives cfg (.javascript last out)) := by
  have bridge := execution_projects cfg
  have early := ((((Alignment.nil strict).eval value).raise error).loop true jump).ready
  have late := ((((Alignment.nil strict).eval value).loop true jump).raise error).ready
  refine ⟨(throw_plan bridge strict true jump value error).script_unique early,?_⟩
  intro out
  exact ⟨late.input out,fun run => by cases ((late_iff bridge strict true jump value error out).mp run).1⟩

end JsProof.JSCert.Typed.Invariant.Script.Series
