import Test262AsyncOptionalAwaitQueue

/-!
The last next call still resumes through Await. The assertion
is evaluated exactly once, including when it fails. An assertion
failure rejects the callback's promise and reaches the rejection
handler with no pending unhandled rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OptionalAwait
open GeneratorMeta (key num flag Store)
open AsyncEdge (Driver Op Total Drains Transition World)

def reportedJob (p : Program) := asserted p.expected (partialSum p.limit)

theorem supported (p : Program) : (reportedJob p).supported = true := by
  unfold reportedJob asserted
  split <;> rfl

def comparedState (p : Program) (s : State) : State :=
  (popped s).notify 0 [.report] (reportedJob p)

theorem ended (p : Program) {s : State} (ready : Ready s (waiting p p.limit)) :
    Drains (driver p) ⟨pending p p.limit,s⟩ 2 (final p) := by
  have moved : (driver p).engine.handle (AsyncEdge.pop ⟨pending p p.limit,s⟩)
      (waiting p p.limit) = some (World.mk (complete p) (comparedState p s)) := by
    change AsyncEdge.send (popped s)
      (react p (popped s).fresh (pending p p.limit) (waiting p p.limit)) = _
    rw [compared]
    exact AsyncEdge.delivered (s := popped s) (complete p) ready.base (supported p)
  refine Drains.next ready.work moved ?_
  have work : (comparedState p s).queue = [(.report,reportedJob p)] := by
    change s.queue.tail ++ _ = _
    rw [ready.work]; rfl
  let t := popped (comparedState p s)
  have pendingThen : t.lookup 2 = some (.pending []) :=
    ((popped s).notify_preserves 0 2 [.report] (reportedJob p) (by decide)).trans ready.result
  have sent : (driver p).engine.handle (AsyncEdge.pop ⟨complete p,comparedState p s⟩)
      (.report,reportedJob p) = some (World.mk (final p) (t.notify 2 [] Async.unitResult)) :=
    AsyncEdge.delivered (final p) pendingThen (r := Async.unitResult) rfl
  refine Drains.next work sent ?_
  apply Drains.idle
  · change (comparedState p s).queue.tail ++ [] = []
    rw [work]; rfl
  · change (if (reportedJob p).isRejection && false then _ else s.unhandled) = []
    rw [Bool.and_false]
    exact ready.caught

theorem continuing (p : Program) (n : Nat) {i : Nat} {s : State}
    (limit : i + n = p.limit) (ready : Ready s (waiting p i)) :
    Drains (driver p) ⟨pending p i,s⟩ (n+2) (final p) := by
  induction n generalizing i s with
  | zero =>
    rw [Nat.add_zero] at limit
    subst i
    exact ended p ready
  | succ n ih =>
    have lt : i < p.limit := limit ▸ Nat.lt_add_of_pos_right (Nat.succ_pos n)
    refine Drains.next ready.work (resumed lt s) ?_
    apply ih
    · rw [Nat.succ_add]; exact limit
    · exact ready.pushed (i+1) (atPull p (i+1)).1

theorem total (p : Program) : Total (driver p) (p.limit+2) (final p) :=
  ⟨_,launched p,continuing p p.limit (Nat.zero_add _) (prepared p)⟩

theorem accepted (p : Program) : accept (final p) = true ↔ p.expected = partialSum p.limit := by
  unfold accept final asserted
  split
  · exact ⟨fun _ => by assumption,fun _ => rfl⟩
  · constructor
    · intro ok; cases ok
    · intro eq; contradiction

def check (p : Program) := (driver p).check (p.limit+2)

theorem check_iff (p : Program) : check p = true ↔ (driver p).Passes :=
  (total p).check_iff.trans (total p).passes_iff.symm

theorem exact_answer (p : Program) : (driver p).Passes ↔ p.expected = partialSum p.limit :=
  (total p).passes_iff.trans (accepted p)

theorem exact_budget (p : Program) (n : Nat) :
    (∃ t, (driver p).run n = some t) ↔ p.limit+2 ≤ n := (total p).budget n

end JsProof.Test262.OptionalAwait
