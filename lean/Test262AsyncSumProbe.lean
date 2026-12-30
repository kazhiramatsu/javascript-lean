import Test262AsyncSumLaws

/-!
An auxiliary realm queues its first independent reaction after the first await is already suspended. Each marker snapshots the $DONE log and schedules just one successor. The admitted exact three-job program has at most one pending program reaction throughout.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSum
open JsProof.Values (Number Datum Text)
open AsyncEdge (Driver Op Execution)
open GeneratorMeta (V key flag str ascii)

namespace Probe

inductive Event where
  | reaction (j : Job)
  | marker (remaining : Nat)
  deriving Repr

structure Capture where
  state : Stage
  q : List Event
  reports : List (List (List Async.Value)) := []

def enter (p : Program) : Capture :=
  let s := issued p
  ⟨s, (s.tasks.queue.map .reaction) ++ [.marker 2],[]⟩

def pop (c : Capture) : Capture := {c with q := c.q.tail}

def send (c : Capture) (t : Stage) : Capture :=
  {c with state := t,q := c.q ++ t.tasks.queue.map .reaction}

def handle (p : Program) (c : Capture) : Event → Option Capture
  | .reaction j =>
    -- The admitted trace has one program job on each program turn.
    -- Remove precisely that head before scheduling its successors.
    ((driver p).engine.handle (AsyncEdge.pop c.state) j).map (send c)
  | .marker left =>
    let rest := match left with
      | 0 => c.q
      | n+1 => c.q ++ [.marker n]
    some {c with q := rest,reports := c.reports ++ [c.state.data.callbacks]}

def engine (p : Program) : Reactions.Engine Capture Event := ⟨Capture.q,pop,handle p⟩

def path (p : Program) (z : Number) : List Event := [
  .reaction (.first,normal p.a),.marker 2,
  .reaction (.second p.a,normal p.b),.marker 1,
  .reaction (.report,normal z),.marker 0]

def exit (p : Program) (z : Number) : Capture :=
  let t := ended p z (agrees p z)
  ⟨t,[],[[],[],t.data.callbacks]⟩

theorem interleaved {p z} (sumOk : sum p.a p.b = some z) :
    Reactions.Runs (engine p) (enter p) (path p z) (exit p z) := by
  let one := (Event.reaction (.second p.a,normal p.b))
  let two := (Event.reaction (.report,normal z))
  let u : Capture := ⟨held p,[one,.marker 1],[[]]⟩
  let v : Capture := ⟨done p z,[two,.marker 0],[[],[]]⟩
  refine .next (js := [.marker 2]) (t := ⟨held p,[.marker 2,one],[]⟩) rfl rfl ?_
  refine .next (js := [one]) (t := u) rfl rfl ?_
  refine .next (js := [.marker 1]) (t := ⟨done p z,[.marker 1,two],[[]]⟩) rfl ?_ ?_
  · change (((driver p).engine.handle (AsyncEdge.pop (held p)) (.second p.a,normal p.b)).map
      (send (pop u))) = _
    rw [right sumOk]; rfl
  refine .next (js := [two]) (t := v) rfl rfl ?_
  refine .next (js := [.marker 0]) (t := ⟨ended p z (agrees p z),[.marker 0],[[],[]]⟩) rfl ?_ ?_
  · change (((driver p).engine.handle (AsyncEdge.pop (done p z)) (.report,normal z)).map
      (send (pop v))) = _
    rw [callback]
    cases agrees p z <;> rfl
  exact .next (js := []) rfl rfl (.idle rfl)

theorem same_end {p z} (sumOk : sum p.a p.b = some z) {events c}
    (ran : Reactions.Runs (engine p) (enter p) events c) :
    events = path p z ∧ c.state = ended p z (agrees p z) ∧
    c.reports = [[],[],c.state.data.callbacks] ∧ c.q = [] := by
  obtain ⟨rfl,rfl⟩ := (interleaved sumOk).deterministic ran
  exact ⟨rfl,rfl,rfl,rfl⟩

end Probe

end JsProof.Test262.AsyncSum
