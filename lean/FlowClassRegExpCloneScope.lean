import FlowClassRegExpClone

/-! Canonicalize inactive slots left open by the relational rules.
    The two fresh identities, active slots and both heaps are fixed
    by the given derivation, without any normalization of heap state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCopy.CopyFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Values (Text)
open RegExpModifier (Source Entered ctorName entered createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff scopeAfter reconstruct)
open RegExpMatch.AccessFlow (check_effect checked)
open RegExpContext (Literal)
open RegExpContext.ContextFlow (Plan heapCell)
open StringScripts (World State matchKey)
open StringScripts.StringFlow (Code OutcomeCode V)
open StringFlags (Realm Scope original)

def refresh (r : Realm) (scope : Scope) := {r with scope := scope}

def rebuild (scope : Scope) (x : Request) (a : Pair) : Pair :=
  let first := scopeAfter scope a.i x.origin.x.code
  { a with
    intermediate := refresh a.intermediate first
    final := refresh a.final (scopeAfter first a.j x.copy.x.code) }

theorem restored {r x a} (proof : Cloned r x a) (scope : Scope) :
    Direct (refresh r scope) x (rebuild scope x a) :=
  ⟨proof.resolve,reconstruct proof.source scope,proof.afterName,
    reconstruct proof.target (scopeAfter scope a.i x.origin.x.code)⟩

theorem rebuilt {r x a} (proof : Cloned r x a) :
    Direct r x (rebuild r.scope x a) := restored proof r.scope

theorem replay {arg seen r x a} (rep : Represents arg seen) (mark : Native r.heap)
    (proof : Cloned r x a) (seenArg : seen a.intermediate.heap) :
    let b := rebuild r.scope x a
    Runs machine (clone arg x) r b b.final ∧ Cloned r x b ∧
      b.intermediate.heap = a.intermediate.heap ∧ b.final.heap = a.final.heap :=
  ⟨(clone_iff rep mark).mpr ⟨rebuilt proof,seenArg,rfl⟩,
   cloned ((rebuilt proof).records mark),rfl,rfl⟩

end JsProof.Test262.RegExpCopy.CopyFlow
