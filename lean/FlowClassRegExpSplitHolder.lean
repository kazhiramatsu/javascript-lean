import FlowClassRegExpSplitInputSite

/-! A species holder and its prototype have distinct fresh identities.
    The prototype's constructor points back to that holder. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitSpecies.SiteFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate)
open RegExpMatch.AccessFlow (path path_effect resolves assign)
open RegExpMatch.SpeciesFlow (constructorFunction closure_effect)
open RegExpResult.ResultFlow (assign_iff create_iff)
open RegExpArray.ArrayFlow (create)
open RegExpSplitSite (onHolder onReceiver)
open RegExpIterator (functionPrototype)
open SpeciesConstructor (ctorKey)
open Values (Text)

def holder : Code ObjectId :=
  (allocate (proto functionPrototype)).bind fun fn =>
  (allocate (proto 0 [(ctorKey,BoxedBrand.link fn)])).bind fun p =>
    .read fun t =>
      let f := proto functionPrototype [(RegExpConstructor.protoKey,.data (.object p) true false false)]
      .write (t.setNode fn f) (.done fn)

theorem holder_iff {h fn t} : Runs machine holder h fn t ↔ RegExpSplitRealm.holder h = (fn,t) := by
  rw [Flow.Linear.runs_iff]
  exact Option.some.injEq _ _ |>.to_iff

theorem holder_nodes {h fn t} (made : Runs machine holder h fn t) :
    h.node fn = none ∧
    ∃ j, t.node j = some (proto 0 [(ctorKey,BoxedBrand.link fn)]) ∧
      t.node fn = some (proto functionPrototype
        [(RegExpConstructor.protoKey,.data (.object j) true false false)]) ∧ j ≠ fn := by
  have eq := holder_iff.mp made
  rw [RegExpSplitRealm.holder] at eq
  cases eq
  let reserve := h.allocate (proto functionPrototype)
  let owner := proto 0 [(ctorKey,BoxedBrand.link reserve.1)]
  let added := reserve.2.allocate owner
  have different : added.1 ≠ reserve.1 := Nat.ne_of_gt (Heap.node_lt (h.node_allocate _))
  refine ⟨h.allocate_fresh (proto functionPrototype),added.1,?_,?_,different⟩
  · exact (Heap.node_setNode_other added.2 different _).trans (reserve.2.node_allocate owner)
  · exact Heap.node_setNode (Heap.allocate_preserves (h.node_allocate (proto functionPrototype)) owner) _

end JsProof.Test262.RegExpSplitSpecies.SiteFlow
