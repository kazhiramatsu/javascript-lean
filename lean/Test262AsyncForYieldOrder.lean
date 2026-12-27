import Test262AsyncForYieldState

/-!
Projection of real FIFO jobs onto the observable protocol. The bookkeeping
jobs omitted by marks still run in the same queue, and are retained
verbatim in the full execution history.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForYield
open Async (bind_some Outcome)
open AsyncForWrite (Input)

inductive Mark where
  | head
  | drain
  | publish
  | first (sent : Outcome)
  | returning
  | closed
  | second (sent : Outcome)
  | done
  deriving Repr

def marks : Job → List Mark
  | (.unwrap ..,_) | (.caught ..,_) => []
  | (.resume _ true,_) => [.head]
  | (.resume _ false,_) => [.drain]
  | (.publish,_) => [.publish]
  | (.first _,r) => [.first r]
  | (.returning,_) => [.returning]
  | (.closed _,_) => [.closed]
  | (.second _,r) => [.second r]
  | (.done _,_) => [.done]

def First.path (h : First) : List Mark :=
  [.head, if h.done then .drain else .publish]

def Invocation.path (call : Invocation) : List Mark :=
  call.first.path ++ [.first (ready 0)]

def Last.active (p : Program) (last : Last) : List Mark :=
  match p.request with
  | .next _ => last.call.path
  | .returning => last.call.path ++ [.returning]

def Last.path (p : Program) (last : Last) : List Mark :=
  match last.route with
  | .exhausted => last.active p ++ [.drain]
  | .closing => last.active p ++ [.closed]
  | .completed => last.active p

def Summary.path (p : Program) (obs : Summary) : List Mark :=
  obs.last.path p ++ [.second (reply obs.last.call.id obs.last.result)]

def Phase.path (p : Program) : Phase → List Mark
  | .waiting => []
  | .preparing _ => [.head]
  | .delivered h => h.path
  | .awaiting call => call.path
  | .finishing last => last.active p
  | .settled last => last.path p
  | .observed obs => obs.path p
  | .reported obs => obs.path p ++ [.done]

structure Called (strict : Bool) (p : Program) (x : Input) (call : Invocation) : Prop where
  first : beginHead strict p x = some call.first
  invoked : invoke p call.first call.id = some call

structure Processed (strict : Bool) (p : Program) (x : Input) (last : Last) : Prop where
  called : Called strict p x last.call
  resumed : match p.request with
    | .next v => resumeNext strict p last.call v = some last
    | .returning => resumeReturn last.call = some last

structure Seen (strict : Bool) (p : Program) (x : Input) (obs : Summary) : Prop where
  processed : Processed strict p x obs.last
  inspected : inspect p obs.last = some obs

def Enabled (strict : Bool) (p : Program) (x : Input) : Phase → Prop
  | .waiting => True
  | .preparing first | .delivered first => beginHead strict p x = some first
  | .awaiting call => Called strict p x call ∧ p.request = .returning
  | .finishing last | .settled last => Processed strict p x last
  | .observed obs | .reported obs => Seen strict p x obs

def Progress (strict : Bool) (p : Program) (x : Input) (a b : Phase) (delta : List Mark) : Prop :=
  Enabled strict p x a → Enabled strict p x b ∧ b.path p = a.path p ++ delta

variable {strict : Bool} {p : Program} {x : Input}
  {id child : Nat} {ops : List Op} {first : First} {phase : Phase}

theorem entered (h : enter strict p x id = some (phase,ops)) :
    Progress strict p x .waiting phase [.head] := by
  intro _
  unfold enter at h
  obtain ⟨head,produced,h⟩ := bind_some h
  cases h
  exact ⟨produced,rfl⟩

theorem requested (h : next strict p x first id child = some (phase,ops)) :
    Progress strict p x (.delivered first) phase [.first (ready 0)] := by
  intro prior
  unfold next at h
  obtain ⟨call,read,handle⟩ := bind_some h
  obtain ⟨eq,number,_⟩ := invoked read
  subst first id
  have called : Called strict p x call := ⟨prior,read⟩
  cases req : p.request <;> rw [req] at handle
  · obtain ⟨last,ran,later⟩ := bind_some handle
    have same := (resumed ran).1
    subst call
    have processed : Processed strict p x last := by
      refine ⟨called,?_⟩
      rw [req]
      exact ran
    cases route : last.route <;> rw [route] at later <;> cases later
    all_goals
      refine ⟨processed,?_⟩
      change last.active p = _
      rw [Last.active,req]
      rfl
  · cases handle
    exact ⟨⟨called,req⟩,rfl⟩

theorem left {call : Invocation} (h : leave call id = some (phase,ops)) :
    Progress strict p x (.awaiting call) phase [.returning] := by
  rintro ⟨called,req⟩
  unfold leave at h
  obtain ⟨last,ran,later⟩ := bind_some h
  have same := (returned ran).1
  subst call
  have processed : Processed strict p x last := by
    refine ⟨called,?_⟩
    rw [req]
    exact ran
  cases route : last.route <;> rw [route] at later <;> cases later
  · refine ⟨processed,?_⟩
    change last.active p = _
    rw [Last.active,req]
    rfl
  · refine ⟨processed,?_⟩
    change last.path p = _
    rw [Last.path,route]
    dsimp only
    rw [Last.active,req]
    rfl

end JsProof.Test262.AsyncForYield
