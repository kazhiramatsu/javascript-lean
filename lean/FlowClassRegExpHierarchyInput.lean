import FlowClassRegExpHierarchyProbe

/-! Evaluate an alias before construction. Executions that do not
    construct a new instance use the unchanged intrinsic realm. -/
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

def aliasPath : Code Unit :=
  (RegExpMatch.AccessFlow.path (path .regexp)).bind fun _ =>
  (RegExpMatch.AccessFlow.check factory).bind fun _ =>
    expectTrue (RegExpKind.intrinsic.constructor StringMatchIterator.ctor)

theorem alias_iff {h} : Runs machine aliasPath initial.heap () h ↔ h = initial.heap := by
  constructor
  · intro ran
    obtain ⟨_,_,base,next⟩ := Runs.bind_iff.mp ran
    obtain ⟨_,rfl⟩ := (path_effect ..).run.mp base
    obtain ⟨_,_,read,last⟩ := Runs.bind_iff.mp next
    obtain ⟨_,rfl⟩ := (check_effect ..).run.mp read
    exact ((Confirms.test ..).run.mp last).2
  intro eq
  exact .bind ((path_effect ..).run.mpr ⟨resolves.mpr installed.root,rfl⟩)
    (.bind ((check_effect ..).run.mpr ⟨checked.mpr created.constructorRead,rfl⟩)
      ((Confirms.test ..).run.mpr ⟨created.constructible,eq⟩))

def fresh : Plan Unit := (createPlan input).bind fun _ => .done ()

theorem fresh_iff {u} : Runs machine fresh initial () u ↔ u = actual.2 := by
  obtain ⟨p,w⟩ := created.fresh
  have exactMake : RegExpModifier.createRx initial input = some (p,sample.id,actual.2) :=
    RegExpModifier.ModifierFlow.reconstruct w initial.scope
  constructor
  · intro ran
    obtain ⟨⟨_,_⟩,_,hit,done⟩ := Runs.bind_iff.mp ran
    cases done
    exact congrArg (fun r => r.2.2) (Option.some.inj ((create_iff.mp hit).symm.trans exactMake))
  rintro rfl
  exact .bind (create_iff.mpr exactMake) .done

def runWith (f : Code Unit) : Plan Unit := heapCell.embed f

theorem run_with {r f} :
    (∃ u, Runs machine (runWith f) r () u) ↔ ∃ t, Runs machine f r.heap () t := by
  constructor
  · rintro ⟨_,hit⟩
    obtain ⟨_,read,_⟩ := heapCell.frame.mp hit
    exact ⟨_,read⟩
  exact fun ⟨_,ran⟩ => ⟨_,heapCell.frame.mpr ⟨_,ran,rfl⟩⟩

def withReceiver (ref : Reference) (f : Code Unit) : Plan Unit :=
  match ref with
  | .result => fresh.bind fun _ => runWith f
  | _ => runWith f

theorem with_receiver {ref f} :
    (∃ u, Runs machine (withReceiver ref f) initial () u) ↔
      ∃ t, Runs machine f ref.heap () t := by
  cases ref with
  | global | originOf => exact run_with
  | result =>
    constructor
    · rintro ⟨_,ran⟩
      obtain ⟨_,_,first,tail⟩ := Runs.bind_iff.mp ran
      cases fresh_iff.mp first
      exact run_with.mp ⟨_,tail⟩
    intro ok
    obtain ⟨_,last⟩ := (run_with (r := actual.2)).mpr ok
    exact ⟨_,.bind (fresh_iff.mpr rfl) last⟩

end JsProof.Test262.RegExpHierarchy.HierarchyFlow
