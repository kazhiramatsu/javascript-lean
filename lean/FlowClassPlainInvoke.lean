import FlowClassPlainCallback
import FlowLinearIsolate

/-! Run replacement with the invocation's method table. The completion,
    positions and world all belong to this particular execution. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringReplacePlain.PlainFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State operations)
open StringScripts.StringFlow (Code V OutcomeCode)
open RegExpMatch.AccessFlow (checked check_effect resolves path path_effect)
open StringPatternBorrow (Frame initial)
open StringPatternOrder (receiver)
open RegExpIterator (globalId)
open PrimitiveHome (key)

abbrev ResultTrace := Strings.Functional.Trace State

def run (ed : Strings.Protocol.Edition) (x : Invocation) : Code ResultTrace :=
  Flow.CallReplacement.dispatch ed (methods x.item) x.item.ops x.request

theorem run_iff {ed x h r t} :
    Runs machine (run ed x) h r t ↔ Invoked ed x h r ∧ r.heap = t :=
  Flow.CallReplacement.dispatched (models _)

def agrees (s : Text) (before after : ResultTrace) : Prop :=
  before.result = .normal s ∧ after.result = .normal s ∧ before.attempted = after.attempted

def accept (s : Text) (before after : ResultTrace) : Code (ResultTrace × ResultTrace) :=
  (expectTrue (decide (before.result = .normal s))).bind fun _ =>
    (expectTrue (decide (after.result = .normal s))).bind fun _ =>
      (expectTrue (decide (before.attempted = after.attempted))).bind fun _ =>
        .done (before,after)

theorem accept_iff {s before after h pair t} :
    Runs machine (accept s before after) h pair t ↔
    agrees s before after ∧ pair = (before,after) ∧ t = h := by
  rw [accept,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,a,next⟩
    obtain ⟨first,rfl⟩ := (Confirms.test ..).run.mp a
    obtain ⟨_,_,b,rest⟩ := Flow.Runs.bind_iff.mp next
    obtain ⟨second,rfl⟩ := (Confirms.test ..).run.mp b
    obtain ⟨_,_,c,done⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨positions,rfl⟩ := (Confirms.test ..).run.mp c
    cases done
    exact ⟨⟨of_decide_eq_true first,of_decide_eq_true second,of_decide_eq_true positions⟩,rfl,rfl⟩
  rintro ⟨⟨a,b,c⟩,rfl,rfl⟩
  exact ⟨(),_,(Confirms.test ..).run.mpr ⟨decide_eq_true a,rfl⟩,
    .bind ((Confirms.test ..).run.mpr ⟨decide_eq_true b,rfl⟩)
      (.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true c,rfl⟩) .done)⟩

end JsProof.Test262.StringReplacePlain.PlainFlow
