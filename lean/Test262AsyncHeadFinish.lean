import Test262AsyncHeadStorage

/-! Normalization of the final assertion, its two possible completions
and the host callback. It applies to any pending store with the three
stable capabilities intact. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncHead
open AsyncEdge (Drains delivered allowed pop send)
open Async (State unitResult Outcome)

def answer (p : Program) := assertion p p.values.getLast?

theorem answer_supported (p : Program) : (answer p).supported = true := by
  unfold answer assertion
  split <;> rfl

def inspectQueue (s : Tasks) : Tasks := (clear s).notify 0 [.inspect] unitResult

def hostQueue (p : Program) (s : Tasks) : Tasks :=
  (clear (inspectQueue s)).notify 3 [.notify] (answer p)

def lastQueue (p : Program) (s : Tasks) : Tasks :=
  (clear (hostQueue p s)).notify 4 [] unitResult

def checked (p : Program) : Cursor :=
  ⟨.checking,[],p.values,p.values.getLast?⟩

def informing (p : Program) : Cursor :=
  ⟨.notifying (answer p),[],p.values,p.values.getLast?⟩

def final (p : Program) : Cursor :=
  ⟨.reported (payload (answer p)),[],p.values,p.values.getLast?⟩

def checking (p : Program) (s : Tasks) : World := ⟨checked p,inspectQueue s⟩
def reporting (p : Program) (s : Tasks) : World := ⟨informing p,hostQueue p s⟩
def completed (p : Program) (s : Tasks) : World := ⟨final p,lastQueue p s⟩

variable {s : Tasks}

theorem user_job (p : Program) (watch : Watching s) :
    p.driver.engine.handle (pop (checking p s)) (.inspect,unitResult) = some (reporting p s) := by
  have pending : (clear (inspectQueue s)).lookup 3 = some (.pending [.notify]) :=
    ((clear s).notify_preserves 0 3 [.inspect] unitResult (by decide)).trans watch.check
  change send (clear (inspectQueue s)) (some (informing p,[.settle 3 (answer p)])) = _
  exact delivered _ pending (answer_supported p)

theorem to_host (p : Program) :
    notify (informing p) (answer p) = some (final p,[.settle 4 unitResult]) := by
  unfold notify
  rw [allowed (show (informing p).phase = .notifying (answer p) from rfl)]
  rfl

theorem host_job (p : Program) (watch : Watching s) :
    p.driver.engine.handle (pop (reporting p s)) (.notify,answer p) = some (completed p s) := by
  have first : (clear (inspectQueue s)).lookup 4 = some (.pending []) :=
    ((clear s).notify_preserves 0 4 [.inspect] unitResult (by decide)).trans watch.host
  have pending : (clear (hostQueue p s)).lookup 4 = some (.pending []) :=
    ((clear (inspectQueue s)).notify_preserves 3 4 [.notify] (answer p) (by decide)).trans first
  change send (clear (hostQueue p s)) (notify (informing p) (answer p)) = _
  rw [to_host]
  exact delivered _ pending (r := unitResult) rfl

theorem no_orphans (p : Program) (watch : Watching s) :
    (lastQueue p s).unhandled = [] := by
  change (if (answer p).isRejection && false then 3 :: s.unhandled else s.unhandled) = []
  rw [watch.handled]
  cases (answer p).isRejection <;> rfl

theorem finish (p : Program) (watch : Watching s) :
    Drains p.driver (checking p s) 2 (final p) := by
  apply Drains.next (js := []) rfl (user_job p watch)
  apply Drains.next (js := []) rfl (host_job p watch)
  exact Drains.idle (s := completed p s) rfl (no_orphans p watch)

theorem acceptance_iff {p : Program} (safe : p.SafeInput) :
    p.driver.accept (final p) = true ↔ p.values.getLast? = p.expected := by
  change decide (Phase.reported (payload (answer p)) = Phase.reported Async.undef) = true ↔ _
  rw [← AsyncEdge.same_iff safe.2.1 safe.2.2.1,answer,assertion]
  cases (AsyncEdge.value p.values.getLast?).same (AsyncEdge.value p.expected) <;> decide

end JsProof.Test262.AsyncHead
