import FlowClassRegExpBirthPair

/-! The lineage case shares the RegExp constructor, capability checks
    and ordinary prototype traversal with the other instance scripts. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpBirth.BirthFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringFlags (Realm Scope)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpModifier.ModifierFlow (createPlan create_iff reconstruct scopeAfter)
open RegExpContext (Literal)
open StringScripts (World getter)
open StringScripts.StringFlow (Code fire fires)
open RegExpMatch.AccessFlow (checked path path_effect resolves)
open RegExpKind (initial)
open RegExpIterator (globalId)
open PrimitiveHome (key)

open RegExpKind.KindFlow (program)

def compile : Program → Plan Unit
  | .flags b qs => flagsPlan b qs
  | .compare a b same => comparePlan a b same
  | .lineage s family expected => program (.receiver s) [.instanceOf family expected]

def Complete (p : Program) :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (compile p) initial) (Flow.VM.start (.done ()) t)

theorem runs {p} : Complete p ↔ ∃ t, Runs machine (compile p) initial () t :=
  ⟨fun ⟨_,ran⟩ => ⟨_,Flow.VM.execution_iff.mp ran⟩,
    fun ⟨_,ran⟩ => ⟨_,Flow.VM.execution_iff.mpr ran⟩⟩

theorem complete_iff {p} : Complete p ↔ Verified p := by
  cases p with
  | flags => exact runs.trans flags_iff
  | compare => exact runs.trans compare_iff
  | lineage s family expected =>
    rw [show Complete (.lineage s family expected) =
      RegExpKind.KindFlow.Complete ⟨.receiver s,[.instanceOf family expected]⟩ from rfl,
      RegExpKind.KindFlow.complete_iff]
    constructor
    · rintro ⟨v,made,seen⟩
      cases seen with | cons hit => exact ⟨v,made,hit⟩
    rintro ⟨v,made,hit⟩
    exact ⟨v,made,.cons hit .nil⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpBirth.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpBirth.BirthFlow
