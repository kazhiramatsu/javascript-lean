import FlowClassScriptCellUpdate
import FlowClassRegExpKindFile
import Test262RegExpBirth

/-! Declarations preserve flag slots and every node distinct from the global. -/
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

def reserve (name : String) : Plan Unit :=
  heapCell.embed (Flow.ScriptCell.reserve globalId (key name))

theorem reserved {r t name} : Runs machine (reserve name) r () t ↔ Declared r name t := by
  rw [reserve,heapCell.frame]
  constructor
  · rintro ⟨_,ran,rfl⟩
    exact ⟨rfl,fun strict => (Flow.ScriptCell.introduced strict).mp ran⟩
  rintro ⟨eq,intro⟩
  refine ⟨t.heap,(Flow.ScriptCell.introduced false).mpr (intro false),?_⟩
  change Realm.mk t.heap r.scope = t
  rw [eq]

theorem other_node (decl : Declared r name t) (ne : j ≠ globalId) :
    t.heap.node j = r.heap.node j :=
  Flow.ScriptCell.other_node ((Flow.ScriptCell.introduced true).mpr (decl.2 true)) ne

def install (name : String) (i : ObjectId) : Plan Unit :=
  heapCell.embed (Flow.ScriptCell.install fire globalId (key name) (.object i))

theorem installed {r t name i} : Runs machine (install name i) r () t ↔
    r.scope = t.scope ∧ GlobalVar.place globalId r.heap (key name) (.object i) = some t.heap := by
  rw [install,heapCell.frame]
  constructor
  · rintro ⟨_,ran,rfl⟩
    exact ⟨rfl,(Flow.ScriptCell.installed fires).mp ran⟩
  rintro ⟨eq,hit⟩
  refine ⟨t.heap,(Flow.ScriptCell.installed fires).mpr hit,?_⟩
  change Realm.mk t.heap r.scope = t
  rw [eq]

end JsProof.Test262.RegExpBirth.BirthFlow
