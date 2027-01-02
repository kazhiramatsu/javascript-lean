import FlowClassRegExpSplitOwner

/-! The relational source predicate uses ordinary reads, whereas its
    executable admission check additionally inspects an own descriptor.
    Parameterize just that lookup, sharing the rest of the execution. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitDynamic.SplitFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate raise)
open RegExpClosures (write localVar read_back)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Values (Text Datum)

abbrev Locate := ObjectId → Code ObjectId

def entry (locate : Locate) (x : Frame) (name : String) (target : Target) :
    Code Site := .read fun h =>
  fetch (choose {x with heap := h} target) fun f =>
  fetch (localVar h name) fun
    | .object i => ((locate i).bind place).bind fun fn => .done ⟨i,fn,f⟩
    | _ => .blocked "non-object receiver"

theorem entry_iff {x name target s t} :
    Runs machine (entry borrowedOwner x name target) x.heap s t ↔
      Ready x name target s t := by
  rw [entry,Runs.read_iff]
  change Runs machine (fetch (choose x target) _) _ _ _ ↔ _
  constructor
  · intro ran
    cases selected : choose x target with
    | none => rw [selected] at ran; cases ran
    | some factory =>
      rw [selected] at ran
      cases found : localVar x.heap name with
      | none => rw [found] at ran; cases ran
      | some v =>
        rw [found] at ran
        cases v with
        | object i =>
          obtain ⟨fn,w,install,done⟩ := Runs.bind_iff.mp ran
          obtain ⟨j,u,seen,installed⟩ := Runs.bind_iff.mp install
          obtain ⟨read,eq⟩ := borrowed_iff.mp seen
          subst u
          cases done
          obtain ⟨z,built,set⟩ := place_iff.mp installed
          exact ⟨selected,found,j,z,read,built,set⟩
        | _ => cases ran
  rintro ⟨selected,found,j,u,seen,built,set⟩
  rw [selected,found]
  exact .bind (.bind (borrowed_iff.mpr ⟨seen,rfl⟩)
    (place_iff.mpr ⟨u,built,set⟩)) .done

end JsProof.Test262.RegExpSplitDynamic.SplitFlow
