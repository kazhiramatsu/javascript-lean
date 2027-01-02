import FlowClassRegExpBirthInit
import FlowClassStringFlagGetter

/-! A fresh instance always reaches the intrinsic accessor. This holds for
    all declared names, not only the names admitted by the source parser. -/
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

open StringFlags (prototype original literal reading)
open StringFlags.FlagFlow (handler handles)
open RegExpFlags (Flag)

def parent : Objects.Object := (initial.heap.node prototype).getD {}

theorem layout (f : Flag) :
    initial.heap.node prototype = some parent ∧
    literal.own f.key = none ∧
    parent.own f.key = some (.accessor (some (reading f)) none false true) := by
  refine ⟨rfl,?_⟩
  cases f <;> exact ⟨rfl,rfl⟩

theorem finds (d : Declared initial b.name r) (c : Created r b v) (f : Flag) :
    Search v.realm.heap v.id f.key 3 (some (RegExpModifier.accessor f)) := by
  obtain ⟨base,empty,attr⟩ := layout f
  have ne : prototype ≠ globalId := by decide
  exact .parent c.target empty rfl
    (.own (c.frame prototype parent ne ((other_node d ne).trans base)) attr)

def flagValue (scope : Scope) (i : ObjectId) (q : Probe) : Code Unit :=
  (Flow.OrdinaryAccess.get (handler scope) i q.property.key (.object i) 3).bind fun
  | .normal (.primitive (.flag b)) => expectTrue (decide (b = q.expected))
  | _ => .blocked "flag accessor did not return a boolean"

theorem flag_run (d : Declared initial b.name r) (c : Created r b v)
    {scope} (slot : original scope v.id = some v.parsed.flags) {q t} :
    Runs machine (flagValue scope v.id q) v.realm.heap () t ↔
    b.source.x.code.contains q.property.unit = q.expected ∧ t = v.realm.heap := by
  have called := StringFlags.flag slot q.property (finds d c q.property)
  have exactGet := Objects.get_iff.mp called
  rw [flagValue,Runs.bind_iff,← c.flags]
  constructor
  · rintro ⟨_,_,read,last⟩
    cases Option.some.inj (exactGet.symm.trans
      ((Flow.OrdinaryAccess.get_iff (handles scope) _ _ _ _).mp read))
    obtain ⟨ok,eq⟩ := (Confirms.test ..).run.mp last
    exact ⟨of_decide_eq_true ok,eq⟩
  rintro ⟨ok,rfl⟩
  exact ⟨_,_,(Flow.OrdinaryAccess.get_iff (handles scope) _ _ _ _).mpr exactGet,
    (Confirms.test ..).run.mpr ⟨decide_eq_true ok,rfl⟩⟩

end JsProof.Test262.RegExpBirth.BirthFlow
