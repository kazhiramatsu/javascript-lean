import Test262AsyncFromHelpersClient

/-!
The two stages of adopting a native promise, for arbitrary FIFO queues.
Reaction installation and result forwarding never implicitly run clients.
The zero-argument success notification is distinct from a failure carrying
even the primitive undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromHelpers
open AsyncFromSync (Machine Message Payload)

variable (s : World) (src dst target : Nat) (site : Site) (out : Async.Outcome)
  (ks js : List (Message Kind))

theorem delayed_adoption :
    (adopt s src target site).tasks.queue =
      s.tasks.queue ++ [(.client src target (.install site),succeed)] ∧
    (adopt s src target site).tasks.lookup target = s.tasks.lookup target ∧
    (adopt s src target site).log = s.log ∧
    (adopt s src target site).extra = s.extra := ⟨rfl,rfl,rfl,rfl⟩

theorem install_pending (live : src < s.tasks.fresh)
    (h : s.tasks.lookup src = some (.pending ks)) :
    ∃ t, installed s src target site succeed = some t ∧
      t.tasks.queue = s.tasks.queue ∧
      t.tasks.lookup src = some (.pending (ks ++
        [.client src s.tasks.fresh (.transfer site target)])) := by
  have pending := (s.tasks.alloc_preserves _ live).trans h
  change ∃ t, link s src target site = some t ∧ _
  unfold link Machine.link
  dsimp only
  rw [Async.State.subscribe_pending pending]
  exact ⟨_,rfl,rfl,s.tasks.alloc.put_here _ _⟩

theorem install_ready (live : src < s.tasks.fresh)
    (h : s.tasks.lookup src = some (.settled out)) :
    ∃ t, installed s src target site succeed = some t ∧
      t.tasks.queue = s.tasks.queue ++
        [(.client src s.tasks.fresh (.transfer site target),out)] ∧
      t.tasks.lookup src = some (.settled out) := by
  have ready := (s.tasks.alloc_preserves _ live).trans h
  change ∃ t, link s src target site = some t ∧ _
  unfold link Machine.link
  dsimp only
  rw [Async.State.subscribe_settled ready]
  exact ⟨_,rfl,rfl,ready⟩

theorem forward_pending (ne : target ≠ dst)
    (h : s.tasks.lookup target = some (.pending ks))
    (free : s.tasks.lookup dst = some (.pending js)) (valid : out.supported = true) :
    ∃ t, forward s dst target out = some t ∧
      t.tasks.lookup target = some (.settled out) ∧
      t.tasks.lookup dst = some (.settled succeed) ∧
      t.tasks.queue = s.tasks.queue ++ Async.jobs ks out ++ Async.jobs js succeed ∧
      t.log = s.log ∧ t.extra = s.extra := by
  let tasks := s.tasks.notify target ks out
  have fresh : tasks.lookup dst = some (.pending js) :=
    (s.tasks.notify_preserves _ _ _ _ ne).trans free
  have retained : (tasks.notify dst js succeed).lookup target = some (.settled out) :=
    (tasks.notify_preserves _ _ _ _ ne.symm).trans (s.tasks.put_here _ _)
  have step : s.settle target out = some {s with tasks} := by
    unfold Machine.settle
    rw [Async.State.settle_pending h _ valid]
    rfl
  unfold forward
  rw [step]
  change ∃ t, Machine.settle {s with tasks} dst succeed = some t ∧ _
  unfold Machine.settle
  dsimp only
  rw [Async.State.settle_pending fresh _ (show succeed.supported = true from rfl)]
  exact ⟨_,rfl,retained,tasks.put_here _ _,rfl,rfl,rfl⟩

theorem done_once (ks : List (Message Kind))
    (pending : s.tasks.lookup dst = some (.pending ks)) :
    ∃ t, finish s dst succeed = some t ∧
      t.extra.reports = s.extra.reports ++ [none] ∧
      t.tasks.lookup dst = some (.settled succeed) := by
  unfold finish Machine.settle
  dsimp only
  rw [Async.State.settle_pending pending _ (show succeed.supported = true from rfl)]
  exact ⟨_,rfl,rfl,s.tasks.put_here _ _⟩

theorem failed_notice (v : Async.Value) (ks : List (Message Kind))
    (pending : s.tasks.lookup dst = some (.pending ks)) :
    ∃ t, finish s dst (.rejected v) = some t ∧
      t.extra.reports = s.extra.reports ++ [some v] := by
  unfold finish Machine.settle
  dsimp only
  rw [Async.State.settle_pending pending _ (show succeed.supported = true from rfl)]
  exact ⟨_,rfl,rfl⟩

end JsProof.Test262.AsyncFromHelpers
