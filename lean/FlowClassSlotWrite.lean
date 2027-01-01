import FlowClassRetarget
import FlowClassCommandGuard
import FlowClassLinearGuard
import FlowClassLinearScope
import FlowDescriptorsStatement
import Test262Arguments

/-! Materialize a mapped parameter assignment only if its live link
    still exists. Keep the old descriptor flags when writing through. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentScripts.MapFlow
open Objects DescriptorScripts
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)
open Flow (Runs)

abbrev Code := Flow.Linear.Code Store

def through (i : ObjectId) (l : Link) : Code Unit :=
  .read fun h =>
  fetch (DescriptorScripts.lookup h l.name) fun v =>
  fetch (h.node i) fun o =>
  fetch (o.own l.key) fun
  | .data _ true e c => .write (h.setNode i (o.put l.key (.data v true e c))) (.done ())
  | _ => .blocked "linked parameter requires writable data"

theorem through_effect (i l h) :
    effect (through i l) h = (writeThrough i h l).map receipt := by
  rw [through,effect,writeThrough]
  apply Flow.Linear.Gate.found
  intro v
  apply Flow.Linear.Gate.found
  intro o
  apply Flow.Linear.Gate.found
  intro d
  cases d with
  | accessor => rfl
  | data _ w => cases w <;> rfl

theorem through_iff {i h l t} : Runs machine (through i l) h () t ↔ Written i h l t :=
  (Flow.Linear.Commands.exact_run (through_effect ..)).trans writeThrough_iff

def push (i : ObjectId) (ls : List Link) : Statement → Code Unit
  | .assign name _ =>
    match ls.find? (fun l => l.name == name) with
    | some l => through i l
    | none => .done ()
  | _ => .done ()

theorem push_effect (i ls s h) :
    effect (push i ls s) h = (propagate i h ls s).map receipt := by
  cases s with
  | assign name rhs =>
    rw [push,propagate]
    cases ls.find? (fun l => l.name == name) with
    | none => rfl
    | some => exact through_effect ..
  | _ => rfl

def statement (strict helper : Bool) (s : Statement) : Code Unit :=
  Flow.RequestFree.embed (Descriptors.checked strict helper s)

theorem statement_iff {strict helper s h t} :
    Runs machine (statement strict helper s) h () t ↔ Acts strict helper h s t :=
  Flow.RequestFree.runs_iff.trans (Descriptors.checked_iff (sys := Flow.plain Empty.elim))

theorem disconnected {ls : List Link} {name : String} (none : ∀ l ∈ ls, (l.name == name) = false)
    (i : ObjectId) (rhs : DescriptorScripts.Expr) (h : Store) :
    Runs machine (push i ls (.assign name rhs)) h () h := by
  induction ls with
  | nil => exact .done
  | cons l ls ih =>
    rw [push,List.find?_cons]
    rw [none l (.head _)]
    have rest := ih (fun j mem => none j (.tail _ mem))
    rw [push] at rest
    exact rest

end JsProof.Test262.ArgumentScripts.MapFlow
