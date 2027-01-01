import FlowAsyncTasks
import Test262ModuleJSONJobs

/-!
Module publication, handler delivery, terminal notification, and an
optional trailing catch. Distinct promises back each continuation.
Each dequeue checks that there is exactly one job of the expected kind.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 8192
namespace JsProof.Test262.ModuleImportComposition
open ModuleImportSpace (Engine Reaction Report Frame result namespaceValue observer)
open ModuleDynamic (returned)
open AsyncTaskComposition (issue)
open Flow.Linear (Code machine effect expansion insist)
open Flow (Runs)

def receive (op : Reaction) : Code Engine Async.Outcome :=
  .action (fun s => ModuleImportSpace.dequeue s op) "wrong continuation"

theorem receive_iff {op : Reaction} {s t : Engine} {out : Async.Outcome} :
    Runs machine (receive op) s out t ↔ ModuleImportSpace.dequeue s op = some (out,t) :=
  Flow.Runs.action_iff

theorem consumed {op : Reaction} {s t : Engine} {out : Async.Outcome}
    (h : Runs machine (receive op) s out t) : s.queue = [(op,out)] ∧ t.queue = [] :=
  ModuleImportSpace.consumed (receive_iff.mp h)

def listeners (op : Reaction) (forward : Bool) : List (AsyncEdge.Op Reaction) :=
  [.alloc,.alloc,.on 0 .publish,.alloc,.on 1 op,.alloc,.on 2 .notify] ++
    (if forward then [.alloc,.on 3 .forward] else []) ++ [.settle 0 returned]

def reach (op : Reaction) (forward : Bool) : Code Engine Unit :=
  (issue (listeners op forward)).bind fun _ =>
    (receive .publish).bind fun done =>
      insist (decide (done = returned)) <|
        (issue [.settle 1 namespaceValue]).bind fun _ =>
          (receive op).bind fun input =>
            insist (decide (input = namespaceValue)) (.done ())

def close (forward : Bool) (notice : Async.Outcome) : Code Engine Async.Outcome :=
  (issue [.settle 3 returned]).bind fun _ =>
    if forward then (receive .forward).bind fun reply =>
      insist (decide (reply = returned)) <|
        (issue [.settle 4 reply]).bind fun _ => .done notice
    else .done notice

def notify (passed forward : Bool) : Code Engine Async.Outcome :=
  (issue [.settle 2 (result passed)]).bind fun _ =>
    (receive .notify).bind (close forward)

def observe (op : Reaction) (passed forward : Bool) : Code Engine Async.Outcome :=
  (reach op forward).bind fun _ => notify passed forward

def Reported (op : Reaction) (passed forward : Bool) (r : Report) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (observe op passed forward) {})
    (Flow.VM.start (.done r.notice) r.state)

theorem published : effect (reach .consume false) {} = ModuleJSON.reach.map (Prod.mk ()) := rfl

theorem waiting (op : Reaction) :
    effect (reach op true) {} = (ModuleImportSpace.reach op).map (Prod.mk ()) := by
  cases op <;> rfl

theorem direct_eq (b : Bool) :
    effect (observe .consume b false) {} = (ModuleJSON.settled b).map (fun r => (r.notice,r.state)) := by
  cases b <;> rfl

theorem forwarded_eq (f : Frame) (b : Bool) :
    effect (observe (observer f) b true) {} =
      (ModuleImportSpace.settled f b).map (fun r => (r.notice,r.state)) := by
  cases f <;> cases b <;> rfl

private theorem recorded {op : Reaction} {b forward : Bool} {r : Report} {report : Option Report}
    (law : effect (observe op b forward) {} = report.map (fun x => (x.notice,x.state))) :
    Reported op b forward r ↔ report = some r := by
  rw [Reported,Flow.Linear.trace_iff,law]
  cases report with
  | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | some q =>
    obtain ⟨a,s⟩ := q
    obtain ⟨b,t⟩ := r
    constructor <;> intro h <;> cases h <;> rfl

theorem direct_iff {b : Bool} {r : Report} :
    Reported .consume b false r ↔ ModuleJSON.settled b = some r := recorded (direct_eq b)

theorem forwarded_iff {f : Frame} {b : Bool} {r : Report} :
    Reported (observer f) b true r ↔ ModuleImportSpace.settled f b = some r :=
  recorded (forwarded_eq f b)

end JsProof.Test262.ModuleImportComposition
