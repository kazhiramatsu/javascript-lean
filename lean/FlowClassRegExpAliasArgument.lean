import FlowClassRegExpAliasBinding

/-! The parameter may reuse the receiver identity, refer to another object,
    or allocate a fresh literal. The flags input is evaluated after the pattern. -/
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

def parameterPlan (name : String) (i : ObjectId) : Input → Plan V
  | .variableRef k => (follow k).bind fun j => .done (.object j)
  | .direct p => argumentPlan name i p

theorem parameter_iff {name i a v} :
    Runs machine (parameterPlan name i a) m v t ↔ parameter m name i a = some (v,t) := by
  cases a with
  | direct => exact argument_iff
  | variableRef k =>
    rw [parameterPlan,Runs.bind_iff,parameter,Option.bind_eq_bind,Assign.bind_some_iff]
    constructor
    · rintro ⟨j,_,first,last⟩
      cases last
      obtain ⟨hit,rfl⟩ := follow_iff.mp first
      exact ⟨j,reference_iff.mpr hit,rfl⟩
    rintro ⟨j,ref,eq⟩
    cases eq
    exact ⟨_,_,follow_iff.mpr ⟨read ref,rfl⟩,.done⟩

theorem parameter_again (eq : Same m n) {name i a v} (hit : Parameter m name i a v t) :
    ∃ u, Runs machine (parameterPlan name i a) n v u ∧ Same t u := by
  cases hit with
  | variableRef seen => exact ⟨_,.bind (read_again eq seen) .done,eq⟩
  | direct seen => exact argument_again eq seen

end JsProof.Test262.RegExpCompileAlias.AliasFlow
