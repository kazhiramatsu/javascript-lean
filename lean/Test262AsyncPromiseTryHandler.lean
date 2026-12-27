import Test262AsyncPromiseTryLaunch

/-!
Registered observer and host jobs share the native queue with the helper's relay and promise assimilation. Success independently checks the full list of dispatched roles and their actual arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseTry
open PromiseMethod (World Pair Job Segment)
open Async (Outcome bind_some)

inductive Role where
  | check | notice | relay | assimilate | forwarding | other
  deriving Repr, DecidableEq

def role (c : Context) : PromiseMethod.Tag → Role
  | .reaction cap _ =>
    if cap = c.notice then .notice else
      if some cap = c.checked then .check else .other
  | .forward target _ => if target.dest = c.observed then .forwarding else .relay
  | .assimilate .. => .assimilate
  | .restore .. => .other

def consume (client : Client) (s : World) (cap : Pair) (r : Outcome) : Option World := do
  let (answer,t) := check client (s.log (.handler cap.dest r)) r
  t.attempt cap answer

def notify (s : World) (cap : Pair) (r : Outcome) : Option World :=
  (report (s.log (.handler cap.dest r)) r).attempt cap Async.unitResult

def react (f : File) (c : Context) (s : World) (cap : Pair) (r : Outcome) : Option World :=
  if cap = c.notice then notify s cap r else
  if some cap = c.checked then consume f.client s cap r else none

def handle (f : File) (c : Context) (s : World) : Job → Option World
  | (.reaction cap _,r) => react f c s cap r
  | j => PromiseMethod.handle s j

def engine (f : File) (c : Context) : Reactions.Engine World Job :=
  ⟨fun s => s.tasks.queue,PromiseMethod.pop,handle f c⟩

variable {f : File} {c : Context} {s t : World} {cap : Pair} {r : Outcome}

theorem consume_segment {client : Client} (h : consume client s cap r = some t) :
    Segment s t := by
  have first := Segment.log s (.handler cap.dest r) rfl (fun _ => rfl)
  have step := check_segment client (s.log (.handler cap.dest r)) r
  unfold consume at h
  cases pair : check client (s.log (.handler cap.dest r)) r with
  | mk out w =>
    rw [pair] at step h
    exact (first.trans step).trans (Segment.attempt h)

theorem notify_segment (h : notify s cap r = some t) : Segment s t :=
  ((Segment.log s (.handler cap.dest r) rfl (fun _ => rfl)).trans
    (report_segment _ _)).trans (Segment.attempt h)

theorem react_segment (ok : react f c s cap r = some t) : Segment s t := by
  unfold react at ok
  split at ok
  · exact notify_segment ok
  · split at ok
    · exact consume_segment ok
    · cases ok

theorem handle_segment {j : Job} (ok : handle f c s j = some t) : Segment s t := by
  obtain ⟨tag,r⟩ := j
  cases tag with
  | reaction => exact react_segment ok
  | forward target ignored => exact Segment.job (j := (.forward target ignored,r)) ok
  | assimilate id receiver method => exact Segment.job (j := (.assimilate id receiver method,r)) ok
  | restore dest original => exact Segment.job (j := (.restore dest original,r)) ok

def event (c : Context) (j : Job) : Role × Outcome := (role c j.1,j.2)

def expected (f : File) (c : Context) : List (Role × Outcome) :=
  let last := (Role.notice,Async.unitResult)
  let r := c.invocation.returned
  match f.client with
  | .direct => [last]
  | .same _ | .caught .. => [(.check,r),last]
  | .throws => [(.relay,r),(.assimilate,Async.unitResult),(.check,r),
      (.forwarding,Async.unitResult),last]

end JsProof.Test262.AsyncPromiseTry
