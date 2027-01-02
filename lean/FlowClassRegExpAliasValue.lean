import FlowClassRegExpAliasInvocation

/-! Single expression execution on an arbitrary machine, including allocations
    hidden by the observational judgment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCompileAlias.AliasFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts.StringFlow (V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch.AccessFlow (checked)
open RegExpRecompile (Machine method optional)
open RegExpRecompile.ChangeFlow (Plan Policy Schedule Session)
variable {m n t : Machine}
open RegExpRecompile.ChangeFlow (read_iff argumentPlan argument_iff argument_again
  apply_iff call_iff respects build build_iff build_again command_iff command_again follows)

def expression : Expression → Plan ObjectId
  | .literal x => build false x
  | .ref k => follow k
  | .call k a f => invokePlan k a f

theorem expression_iff {x i} :
    Runs machine (expression x) m i t ↔ evaluate m x = some (i,t) := by
  cases x with
  | literal => exact build_iff
  | call => exact invoke_iff
  | ref k =>
    rw [expression,follow_iff,evaluate,Option.bind_eq_bind,Assign.bind_some_iff]
    constructor
    · rintro ⟨hit,rfl⟩
      exact ⟨_,reference_iff.mpr hit,rfl⟩
    rintro ⟨_,hit,eq⟩
    cases eq
    exact ⟨read hit,rfl⟩

theorem expression_again (eq : Same m n) {x i} (seen : Evaluated m x i t) :
    ∃ u, Runs machine (expression x) n i u ∧ Same t u := by
  cases seen with
  | literal hit => exact build_again eq hit
  | call hit => exact invoke_again eq hit
  | ref hit => exact ⟨_,read_again eq hit,eq⟩

end JsProof.Test262.RegExpCompileAlias.AliasFlow
