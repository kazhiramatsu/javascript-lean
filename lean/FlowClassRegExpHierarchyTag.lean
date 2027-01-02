import FlowClassRegExpHierarchySet
import FlowClassOrdinaryTag

/-! Evaluate the fallback builtin tag before Get(@@toStringTag). For a
    borrowed call the receiver, not the method owner, determines the brand. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpHierarchy.HierarchyFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World getter)
open StringScripts.StringFlow (Code fire fires)
open RegExpMatch.AccessFlow (checked check_effect path_effect resolves assign assign_effect assigned)
open RegExpKind (Family)
open StringFlags (prototype)
open RegExpContext.ContextFlow (Plan heapCell)
open StringFlags (Realm)
open RegExpModifier.ModifierFlow (createPlan create_iff)
open RegExpKind.KindFlow (inspectPlan inspect_iff trace_iff)

open StringFlags (Scope)
open Values (Text)
open StringScripts (State)

def readTag : Flow.OrdinaryTag.Reader State Empty Empty :=
  fun i k recv => Flow.OrdinaryAccess.get fire i k recv 3

theorem tag_reads (scope) : Flow.OrdinaryTag.Reads machine (classify scope) readTag :=
  fun i k v => Flow.OrdinaryAccess.get_iff fires i k v 3

theorem ordered (scope h i) : Tagging.Ordered (classify scope) h (.object i) := by
  intro _ _ _ _ _ _ _ _ _ bad
  cases bad

def label (scope : Scope) (i : ObjectId) (s : Text) : Code Unit :=
  (Flow.OrdinaryTag.compile (classify scope) readTag (.object i)).bind fun
  | .normal v => expectTrue (decide (v = .primitive (.text s)))
  | _ => .blocked "abrupt toString"

theorem label_iff {scope i h t s} : Runs machine (label scope i s) h () t ↔
    Tagging.Describes (classify scope) h (.object i) (.normal (.primitive (.text s)),t) := by
  rw [label,Runs.bind_iff]
  constructor
  · rintro ⟨c,u,compiled,next⟩
    have call := Tagging.sound ((Flow.OrdinaryTag.compiled (tag_reads scope) _).mp compiled)
    cases c with
    | normal v =>
      obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp next
      cases of_decide_eq_true ok
      exact call
    | _ => cases next
  intro hit
  exact ⟨_,_,(Flow.OrdinaryTag.compiled (tag_reads scope) _).mpr
    (Tagging.complete (ordered scope h i) hit),(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def instanceTag (s : Text) : Code Unit :=
  installMethod.bind fun _ => label actual.2.scope sample.id s

def protoTag (s : Text) : Code Unit :=
  (RegExpMatch.AccessFlow.path borrowedPath).bind fun _ => label initial.scope prototype s

theorem instance_tag {s} : (∃ t, Runs machine (instanceTag s) sample.heap () t) ↔
    Verified (.instanceTag s) := by
  constructor
  · rintro ⟨t,ran⟩
    obtain ⟨_,h,set,done⟩ := Runs.bind_iff.mp ran
    cases install_method.mp set
    have hit := label_iff.mp done
    cases congrArg Prod.snd (Tagging.deterministic hit borrowed.invocation)
    exact .receiverTag borrowed hit
  intro ok
  cases ok with | receiverTag _ seen =>
  exact ⟨_,.bind (install_method.mpr rfl) (label_iff.mpr seen)⟩

theorem proto_tag {s} : (∃ t, Runs machine (protoTag s) initial.heap () t) ↔
    Verified (.protoTag s) := by
  constructor
  · rintro ⟨t,ran⟩
    obtain ⟨_,_,pathHit,done⟩ := Runs.bind_iff.mp ran
    obtain ⟨_,rfl⟩ := (path_effect ..).run.mp pathHit
    have hit := label_iff.mp done
    cases congrArg Prod.snd (Tagging.deterministic hit borrowed_prototype.2.2)
    exact .prototypeTag installed hit
  intro ok
  cases ok with | prototypeTag _ seen =>
  exact ⟨_,.bind ((path_effect ..).run.mpr ⟨resolves.mpr borrowed_path,rfl⟩)
    (label_iff.mpr seen)⟩

end JsProof.Test262.RegExpHierarchy.HierarchyFlow
