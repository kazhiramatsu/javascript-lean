import FlowClassWordTransfer

/-! Allocate the original and clone in the realm returned by Set. Only then allocate the iterator. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpWord.BindingFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine isolate expectTrue Confirms)
open RegExpActions.AdvanceFlow (read read_iff)
open RegExpContext.ContextFlow (Plan heapCell allocate)
open RegExpIterator (flags)
open RegExpIterator.CloneFlow (test accepted method located select selected observedFlags
  observed prepared prepared_run allocated)
open Strings.Composition (text)
open StringScripts (World getter proto)
open StringScripts.StringFlow (Code V fire fires)
variable {b : Binding} {s : Text} {g : Bool} {r : StringFlags.Realm}

def active (b : Binding) (g : Bool) := {(b.copy g).2 with heap := (b.start g).2}

def instantiate (s : Text) (g : Bool) : Plan ObjectId :=
  (allocate (flags g)).bind fun i =>
  (selectClone i s g).bind fun _ =>
  (allocate (flags g)).bind fun j =>
  (transfer i j).bind fun _ =>
  (expectTrue (decide ((flags g).contains 103 = g))).bind fun _ =>
  (expectTrue (decide (((flags g).contains 117 || (flags g).contains 118) = false))).bind fun _ =>
    heapCell.embed (StringScripts.StringFlow.allocate (proto RegExpIterator.prototype))

theorem instantiated (ok : Reloaded b s g) :
    Runs machine (instantiate s g) b.realm generatorId (active b g) := by
  have made : Runs machine
      (heapCell.embed (StringScripts.StringFlow.allocate (proto RegExpIterator.prototype)))
      (b.copy g).2 (b.start g).1 (active b g) :=
    Flow.Linear.runs_iff.mpr (RegExpMatch.SpeciesFlow.reserve ..)
  rw [ok.id] at made
  exact .bind (allocated ok.original) (.bind (selected_clone ok)
    (.bind (allocated ok.created) (.bind (transferred ok)
      (.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true ok.global,rfl⟩)
        (.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true ok.unicode,rfl⟩) made)))))

end JsProof.Test262.RegExpWord.BindingFlow
