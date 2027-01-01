import FlowClassRegExpModifierCreate

/-! Resolve the inherited accessor without invoking it, then read the
    selected descriptor with the original receiver. Local pattern modes
    are unavailable to this plan. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpModifier.ModifierFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)
open RegExpMatch.AccessFlow (check_effect assign assign_effect assigned)
open RegExpFault (ascii Input)
open RegExpSyntax (Chars)
open RegExpContext (Literal)
open StringFlags (Scope Realm original)
open RegExpContext.ContextFlow (heapCell Plan remember)
open RegExpConstructor (raw zero)

open RegExpFlags (Flag)
open Flow.OrdinaryAccess (lookup unchanged)

def getter (scope : Scope) (i : ObjectId) (hit : Option Found) (b : Bool) : Code Unit :=
  (emit fun h => readDescriptor (StringFlags.getter scope) h (.object i)
    (hit.map Found.descriptor)).bind fun
  | .normal (.primitive (.flag v)) => expectTrue (decide (v = b))
  | _ => .blocked "flag getter did not return a Boolean"

def property (scope : Scope) (i : ObjectId) (f : Flag) (b : Bool) : Code Unit :=
  (Flow.OrdinaryAccess.lookup i f.key 3).bind fun hit =>
    if hit = some (accessor f) then getter scope i hit b
    else .blocked "expected inherited flag accessor"

theorem getter_effect {scope i flags f h} (b)
    (brand : original scope i = some flags) (found : Search h i f.key 3 (some (accessor f))) :
    Confirms h (getter scope i (some (accessor f)) b) (decide (flags.contains f.unit = b)) := by
  have hit := Objects.get_iff.mp (StringFlags.flag brand f found)
  rw [Objects.get,search_iff.mp found] at hit
  rw [Confirms,getter,sequence,Flow.Linear.emit_effect]
  dsimp only [Option.map_some] at hit
  rw [Option.map_some,Option.some.inj hit]
  exact Confirms.test _ _

theorem property_iff {scope p i h f b u} (brand : original scope i = some p.flags) :
    Runs machine (property scope i f b) h () u ↔ Observed scope p i h (.property f b) u := by
  rw [property,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨hit,t,first,done⟩
    obtain ⟨searched,rfl⟩ := unchanged.mp first
    split at done
    next yes =>
      subst hit
      have found := search_iff.mpr searched
      obtain ⟨expected,rfl⟩ := (getter_effect b brand found).run.mp done
      have same := of_decide_eq_true expected
      subst b
      exact .property found rfl (StringFlags.flag brand f found)
    next => rw [Flow.Linear.runs_iff] at done;cases done
  · intro seen
    cases seen with
    | property found eq _ =>
      refine ⟨_,_,unchanged.mpr ⟨search_iff.mp found,rfl⟩,?_⟩
      rw [ite_eq_left rfl]
      exact (getter_effect b brand found).run.mpr ⟨decide_eq_true eq,rfl⟩

theorem stable {scope i h f b t} {p q : Literal} (same : p.flags = q.flags)
    (first : original scope i = some p.flags) :
    Observed scope p i h (.property f b) t ↔ Observed scope q i h (.property f b) t :=
  (property_iff first).symm.trans (property_iff (first.trans (congrArg some same)))

end JsProof.Test262.RegExpModifier.ModifierFlow
