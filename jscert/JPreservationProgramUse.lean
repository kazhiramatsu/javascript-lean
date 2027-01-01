import JPreservationProgramFinish
import JPreservationEquivalence

/-! Open scripts here begin with a supplied initialized state and context.
    Instantiating globals before that step is a separate obligation. -/
namespace JsProof.JSCert.Typed.Invariant.Script
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {b : Bool} {s : St} {cx : Ctx} {x : ExtProg} {o : Out} {p t r : T}

theorem one_iff (cfg : Input) (body : Effect cfg s.val cx.val p t r) (code : x.val = one b p) :
    Execution.Derives cfg (.prog s cx x o) ↔ o.val = done t r :=
  execution_iff (execution_projects cfg) body code

theorem one_preserved (cfg : Input) (body : Effect cfg s.val cx.val p t r)
    (code : x.val = one b p) (d : Execution.Derives cfg (.prog s cx x o)) :
    Certified (.prog s cx x o) s.val cx.val t r :=
  certify (execution_projects cfg) body code d

theorem one_repeats (cfg : Input) (state : StateOK s.val) (context : Context s.val cx.val)
    (jump : Bool) (code : x.val = one b (Loop.repeatStmt jump)) :
    ¬Execution.Derives cfg (.prog s cx x o) := by
  have bridge := execution_projects cfg
  obtain ⟨source,_,never⟩ := Loop.repeating (st := s) (cx := cx) bridge state context jump
  intro d
  obtain ⟨mid,run,_⟩ := visit bridge state context source d code
  exact never mid.val run

end JsProof.JSCert.Typed.Invariant.Script
