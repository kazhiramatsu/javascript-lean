import FlowClassPrototypeReached
import FlowClassRegExpKindFile
import Test262RegExpHierarchy

/-! A newly installed property is observed on the actual post-write heap.
    The successful search must end at the prototype that received it. -/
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

def descriptor (i : ObjectId) (k : Key) (want : Option Found) : Code Unit :=
  (Flow.OrdinaryAccess.lookup i k 3).bind fun hit => expectTrue (decide (hit = want))

theorem descriptor_iff {i k want h t} :
    Runs machine (descriptor i k want) h () t ↔ Search h i k 3 want ∧ t = h := by
  rw [descriptor,Runs.bind_iff]
  constructor
  · rintro ⟨hit,_,read,done⟩
    obtain ⟨eq,rfl⟩ := Flow.OrdinaryAccess.unchanged.mp read
    obtain ⟨ok,last⟩ := (Confirms.test ..).run.mp done
    cases of_decide_eq_true ok
    exact ⟨search_iff.mpr eq,last⟩
  rintro ⟨hit,last⟩
  subst t
  exact ⟨want,h,Flow.OrdinaryAccess.unchanged.mpr ⟨search_iff.mp hit,rfl⟩,
    (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def ancestor (i j : ObjectId) : Code Unit :=
  (Flow.PrototypeGraph.contains i j).bind expectTrue

theorem ancestor_iff {i j h t} :
    Runs machine (ancestor i j) h () t ↔ Reach h i j ∧ t = h := by
  rw [ancestor,Flow.Linear.joined,← Flow.PrototypeGraph.reaches_bounded]
  constructor
  · rintro ⟨b,u,walk,done⟩
    obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp done
    rw [Flow.PrototypeGraph.contains_effect,yes] at walk
    cases found : Lineage.contains h i j with
    | none => rw [found] at walk; cases walk
    | some => rw [found] at walk; cases walk; exact ⟨rfl,rfl⟩
  rintro ⟨hit,last⟩
  subst t
  refine ⟨true,h,?_,(Confirms.test ..).run.mpr ⟨rfl,rfl⟩⟩
  rw [Flow.PrototypeGraph.contains_effect,hit]
  rfl

def probe (p : Probe) : Code Unit :=
  (RegExpMatch.AccessFlow.path (path p.holder)).bind fun _ =>
  (descriptor p.target p.field none).bind fun _ =>
  (assign p.owner p.field (Probe.valueOf p.value)).bind fun _ =>
  (RegExpMatch.AccessFlow.path p.source.reads).bind fun _ =>
  (ancestor p.target p.owner).bind fun _ =>
  (descriptor p.target p.field (some ⟨p.owner,p.stored⟩)).bind fun _ =>
    RegExpMatch.AccessFlow.check p.expectedRead

theorem probe_iff {p t} : Runs machine (probe p) p.before () t ↔ p.Done t := by
  constructor
  · intro ran
    obtain ⟨_,_,left,n1⟩ := Runs.bind_iff.mp ran
    obtain ⟨root,rfl⟩ := (path_effect ..).run.mp left
    obtain ⟨_,_,test,n2⟩ := Runs.bind_iff.mp n1
    obtain ⟨empty,rfl⟩ := descriptor_iff.mp test
    obtain ⟨_,u,stored,n3⟩ := Runs.bind_iff.mp n2
    obtain ⟨_,_,right,n4⟩ := Runs.bind_iff.mp n3
    obtain ⟨bound,rfl⟩ := (path_effect ..).run.mp right
    obtain ⟨_,_,step,n5⟩ := Runs.bind_iff.mp n4
    obtain ⟨link,rfl⟩ := ancestor_iff.mp step
    obtain ⟨_,_,seen,done⟩ := Runs.bind_iff.mp n5
    obtain ⟨found,rfl⟩ := descriptor_iff.mp seen
    obtain ⟨read,rfl⟩ := (check_effect ..).run.mp done
    exact ⟨fun _ => created,resolves.mp root,empty,
      assigned.mp ((Flow.Linear.Commands.exact_run (assign_effect ..)).mp stored),
      resolves.mp bound,link,found,checked.mp read⟩
  intro d
  exact .bind ((path_effect ..).run.mpr ⟨resolves.mpr d.named,rfl⟩)
    (.bind (descriptor_iff.mpr ⟨d.fresh,rfl⟩)
      (.bind ((Flow.Linear.Commands.exact_run (assign_effect ..)).mpr (assigned.mpr d.written))
        (.bind ((path_effect ..).run.mpr ⟨resolves.mpr d.bound,rfl⟩)
          (.bind (ancestor_iff.mpr ⟨d.inherited,rfl⟩)
            (.bind (descriptor_iff.mpr ⟨d.retrieved,rfl⟩)
              ((check_effect ..).run.mpr ⟨checked.mpr d.observed,rfl⟩))))))

end JsProof.Test262.RegExpHierarchy.HierarchyFlow
