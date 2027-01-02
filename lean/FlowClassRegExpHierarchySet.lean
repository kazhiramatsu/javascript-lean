import FlowClassRegExpHierarchyInput

/-! Replace the inherited method by an own data descriptor. Reads of the
    method see the new object while the internal matcher slot survives. -/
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
open RegExpMatch (Lookup)

def installMethod : Code Unit :=
  (RegExpMatch.AccessFlow.path (path .object)).bind fun _ =>
  (RegExpMatch.AccessFlow.check toStringRef).bind fun _ =>
  (descriptor sample.id Conversion.toStringKey
    (some ⟨prototype,BoxedBrand.link regExpMethod⟩)).bind fun _ =>
  (assign sample.id Conversion.toStringKey (.object objectMethod)).bind fun _ =>
  (descriptor sample.id Conversion.toStringKey
    (some ⟨sample.id,.data (.object objectMethod) true true true⟩)).bind fun _ =>
  RegExpMatch.AccessFlow.check ⟨sample.id,Conversion.toStringKey,.object objectMethod⟩

theorem install_method {t} : Runs machine installMethod sample.heap () t ↔ t = reassigned := by
  constructor
  · intro ran
    obtain ⟨_,_,obj,r1⟩ := Runs.bind_iff.mp ran
    obtain ⟨_,rfl⟩ := (path_effect ..).run.mp obj
    obtain ⟨_,_,read,r2⟩ := Runs.bind_iff.mp r1
    obtain ⟨_,rfl⟩ := (check_effect ..).run.mp read
    obtain ⟨_,_,search,r3⟩ := Runs.bind_iff.mp r2
    obtain ⟨_,rfl⟩ := descriptor_iff.mp search
    obtain ⟨_,u,put,r4⟩ := Runs.bind_iff.mp r3
    have written := (Flow.Linear.Commands.exact_run (assign_effect ..)).mp put
    have fixed := assigned.mpr borrowed.shadow
    have eq := Option.some.inj (written.symm.trans fixed)
    obtain ⟨_,_,own,last⟩ := Runs.bind_iff.mp r4
    obtain ⟨_,same⟩ := descriptor_iff.mp own
    exact ((check_effect ..).run.mp last).2.trans (same.trans eq)
  rintro rfl
  have base : RegExpMatch.Resolved sample.heap (path .object) := RegExpMatch.resolved rfl
  exact .bind ((path_effect ..).run.mpr ⟨resolves.mpr base,rfl⟩)
    (.bind ((check_effect ..).run.mpr ⟨checked.mpr borrowed.method,rfl⟩)
      (.bind (descriptor_iff.mpr ⟨borrowed.inherited,rfl⟩)
        (.bind ((Flow.Linear.Commands.exact_run (assign_effect ..)).mpr
          (assigned.mpr borrowed.shadow))
          (.bind (descriptor_iff.mpr ⟨borrowed.owned,rfl⟩)
            ((check_effect ..).run.mpr ⟨checked.mpr borrowed.read,rfl⟩)))))

def borrowedPath := path .object ++ [toStringRef,callRef] ++ path .regexp

theorem borrowed_path : RegExpMatch.Resolved initial.heap borrowedPath :=
  RegExpMatch.resolved rfl

end JsProof.Test262.RegExpHierarchy.HierarchyFlow
