import FlowAsyncReturnedRecord

/-! Route the two user reactions by destination identity. Rejected
    inputs use native forwarding through the absent handler. No other
    job is eligible to increment the closure counter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncReturnedComposition
open Values
open AsyncReturned (Body Closure Client Seed State Verdict)
open PromiseMethod (World Pair Link Job)
open Flow (Runs)

open AsyncReturned (Action functionValue)

def judge (c : Client) (cap : Pair) (v : Async.Value) (n : Nat) : Code Action :=
  .read fun _ =>
    if !v.same (.scalar c.expected) then .done (.record cap v .badValue)
    else .read fun _ =>
      if !(PromiseMethod.number n).same (.scalar c.count) then .done (.record cap v .badCount)
      else .done (.record cap v .passed)

def reply (c : Client) (cap : Pair) (v : Async.Value) (n : Nat) : Code Action :=
  if cap.dest = c.seed.firstId then
    if v = functionValue then
      (value c.seed.implementation).bind fun fn => .done (.call cap fn)
    else .blocked "expected the returned function"
  else if cap.dest = c.seed.firstId + 1 then judge c cap v n
  else .blocked "unexpected callback destination"

def decode (c : Client) (j : Job) (n : Nat) : Code Action :=
  match j with
  | (.reaction cap (.thenPair (.callback []) .absent),.fulfilled v) => reply c cap v n
  | _ => .done (.native j)

def perform : Action → Code Unit
  | .call cap fn => call cap fn
  | .record cap v d => record cap v d
  | .native j => promises.lift id (PromiseMethodComposition.handle j)

def handle (c : Client) (j : Job) : Code Unit :=
  .read fun s => (decode c j s.count).bind perform

def scheduler (c : Client) : QueueComposition.Scheduler State Job Client (List Job) :=
  ⟨c,id,some,fun _ => rfl,handle c⟩

def expand (c : Client) := (scheduler c).dispatch c.engine
abbrev machine := Flow.plain expand

variable {m : System}

theorem judge_exact (c : Client) (cap : Pair) (v : Async.Value) (n : Nat) :
    Reads m (judge c cap v n) (some (.record cap v (c.judge v n))) := by
  intro s a t
  unfold judge Client.judge
  rw [Runs.read_iff]
  cases v.same (.scalar c.expected)
  · exact Reads.done
  · rw [ite_eq_right (show (!true) ≠ true from Bool.false_ne_true),Runs.read_iff]
    cases (PromiseMethod.number n).same (.scalar c.count) <;> exact Reads.done

theorem reply_exact (c : Client) (cap : Pair) (v : Async.Value) (s : State) :
    Reads m (reply c cap v s.count)
      (c.decode s (.reaction cap (.thenPair (.callback []) .absent),.fulfilled v)) := by
  dsimp only [reply,Client.decode]
  by_cases dest : cap.dest = c.seed.firstId
  · rw [ite_eq_left dest,ite_eq_left dest]
    by_cases expected : v = functionValue
    · rw [ite_eq_left expected,guard,ite_eq_left expected]
      apply Reads.bind (Reads.value _)
      exact fun _ => Reads.done
    · rw [ite_eq_right expected,guard,ite_eq_right expected]
      exact Reads.fail
  · rw [ite_eq_right dest,ite_eq_right dest]
    by_cases next : cap.dest = c.seed.firstId + 1
    · rw [ite_eq_left next,guard,ite_eq_left next]
      exact judge_exact _ _ _ _
    · rw [ite_eq_right next,guard,ite_eq_right next]
      exact Reads.fail

theorem decode_exact (c : Client) (s : State) (j : Job) :
    Reads m (decode c j s.count) (c.decode s j) := by
  obtain ⟨tag,r⟩ := j
  cases tag with
  | reaction cap link =>
    cases link with
    | thenPair ok err =>
      cases ok with
      | callback xs =>
        cases xs with
        | nil => cases err <;> cases r <;> first | exact Reads.done | exact reply_exact _ _ _ _
        | cons => exact Reads.done
      | _ => exact Reads.done
    | cleanup => exact Reads.done
  | _ => exact Reads.done

theorem perform_exact (s : State) (a : Action) :
    Steps m (perform a) s (AsyncReturned.perform s a) := by
  cases a with
  | call => exact call_exact _ _ _
  | record => exact record_exact _ _ _ _ _
  | native => exact Steps.native (PromiseMethodComposition.handle_exact _ _)

theorem handle_exact (c : Client) (s : State) (j : Job) :
    Steps m (handle c j) s (c.handle s j) := by
  apply Steps.read
  intro t
  rw [Runs.bind_iff,Client.handle]
  constructor
  · rintro ⟨a,u,read,step⟩
    obtain ⟨ok,rfl⟩ := (decode_exact _ _ _).mp read
    rw [ok]
    exact (perform_exact _ _).mp step
  · cases eq : c.decode s j with
    | none => intro bad; cases bad
    | some a =>
      exact fun h => ⟨_,_,(decode_exact _ _ _).mpr ⟨eq,rfl⟩,(perform_exact _ _).mpr h⟩

theorem installed (c : Client) : (scheduler c).Fits c.engine machine :=
  ⟨fun _ => trivial,rfl,fun j s _ => handle_exact c s j⟩

end JsProof.Test262.AsyncReturnedComposition
