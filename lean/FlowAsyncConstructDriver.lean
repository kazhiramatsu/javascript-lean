import FlowAsyncConstructReply
import FlowAsyncEdgePrefix

/-!
A normal forwarding job bypasses the failure listener. The final
handler records the delivered argument before settling its child.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncConstructComposition
open AsyncConstruct
open Values (Text Datum)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def notify (s : Actor) (v : Async.Value) (id : Nat) : Code World Batch :=
  .done ({s with reports := s.reports ++ [v]},[.settle id Async.unitResult])

def handle (p : Client) (s : Actor) : Job → Code World Batch
  | (.yieldValue,r) => discharge s r
  | (.compare id dst,r) =>
    match p with
    | .invoke c => test c s id dst r
    | .early _ => .blocked "missing iterator client"
  | (.rejection,r) => inspectError s r
  | (.forward,.fulfilled v) => .done (s,[.settle 3 (.fulfilled v)])
  | (.forward,.rejected e) => notify s e 3
  | (.report dst,.fulfilled v) | (.report dst,.rejected v) => notify s v dst

theorem handle_eq (p s j w) :
    effect (handle p s j) w = (dispatch p s j).map (fun x => (x,w)) := by
  obtain ⟨task,r⟩ := j
  cases task with
  | yieldValue => exact discharge_eq _ _ _
  | compare =>
    cases p with
    | invoke => exact test_eq _ _ _ _ _ _
    | early => rfl
  | rejection => exact inspectError_eq _ _ _
  | forward | report => cases r <;> rfl

def record (p : Client) (s : Actor) (j : Job) : Code World Batch :=
  (handle p s j).bind fun out => .done ({out.1 with history := s.history ++ [j.1]},out.2)

theorem record_eq (p k s j w) :
    effect (record p s j) w = (next p k s j).map (fun x => (x,w)) := by
  rw [record,Flow.Linear.sequence,handle_eq,next]
  rcases dispatch p s j with _|⟨_,_⟩ <;> rfl

def plans (p : Client) : AsyncEdgeComposition.Plans (driver p) :=
  ⟨launch p,fun _ => record p,launch_eq p,record_eq p⟩

abbrev implementation (p : Client) := (plans p).implementation
abbrev Trace (p : Client) := (implementation p).Trace

variable {p : Client} {s t u : World} {js : List Job} {n : Nat}

theorem trace_iff : Trace p s js t ↔ Execution p s js t :=
  (implementation p).trace_iff

theorem seen (run : Trace p s js t) (cut : (implementation p).Prefix n u) :
    u.data.history = (js.take n).map Prod.fst := by
  apply cut.history run (fun jobs actor => actor.history = jobs.map Prod.fst)
  · intro _ _ started
    exact (before_start started).1
  · intro prior fresh x j y ops step known
    rw [recorded (p := p) (fresh := fresh) (j := j) (s := x) (ops := ops) step,known,List.map_append]
    rfl

theorem origin (run : Trace p s js t) :
    Origin p ∧ view t.data = expected p ∧ js.map Prod.fst = (expected p).history ∧
      (∀ fuel, (driver p).run fuel = some t ↔ (expected p).history.length ≤ fuel) := by
  have e := trace_iff.mp run
  exact ⟨AsyncConstruct.origin e,observed e,history e,budget e⟩

end JsProof.Test262.AsyncConstructComposition
