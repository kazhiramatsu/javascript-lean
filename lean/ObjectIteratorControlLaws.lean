import ObjectIteratorControl

/-!
Observable laws for re-entrant next and return, including identity
and descriptor guarantees for done result objects and two-level close
precedence under nested flatMap iteration.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Helper
open Assignment.Closing (Hooks Closed close close_iff)

variable {S : Type}

variable {m : Machine S} {h t : Memory S} {q : Request} {out : Answer S}
  {ops : Hooks (Cell S)} {outer : ObjectId} {inner : Option Record} {z : Closing S}

theorem pair_iff : closePair ops h outer inner = some z ↔ PairClosed ops h outer inner z := by
  constructor
  · intro ok
    cases inner with
    | none => exact .direct (close_iff.mp ok)
    | some r =>
      obtain ⟨⟨_,_⟩,inside,outside⟩ := Assign.bind_some_iff.mp ok
      exact .nested (close_iff.mp inside) (close_iff.mp outside)
  · intro ok
    cases ok with
    | direct closed => exact close_iff.mpr closed
    | nested a b =>
      rw [closePair,close_iff.mpr a]
      exact close_iff.mpr b

theorem inner_throw_dominates {i : Record} {e : Value} {read}
    (failed : Closed ops h i.iterator (.normal ()) (.throwValue e,t))
    (returned : Get ops.call t outer Assignment.Closing.returnKey (.object outer) t.nodes.length read) :
    closePair ops h outer (some i) =
      some (.throwValue e,(Assignment.Closing.invoke ops outer read).2) :=
  pair_iff.mpr (.nested failed ⟨_,returned,rfl⟩)

theorem resume_iff : resume m h q = some out ↔ Resumed m h q out := by
  constructor
  · intro ok
    unfold resume at ok
    cases state : h.extra.phase with
    | executing => rw [state] at ok;cases ok;exact .busy state
    | completed => rw [state] at ok;cases ok;exact .stopped state
    | suspendedStart =>
      rw [state] at ok
      cases q with
      | next =>
        obtain ⟨_,run,rfl⟩ := Assign.map_some ok
        exact .begin state run
      | leave =>
        obtain ⟨_,close,rfl⟩ := Assign.map_some ok
        exact .before state (close_iff.mp close)
    | suspendedYield inner =>
      rw [state] at ok
      cases q with
      | next =>
        obtain ⟨_,run,rfl⟩ := Assign.map_some ok
        exact .again state run
      | leave =>
        obtain ⟨_,close,rfl⟩ := Assign.map_some ok
        exact .after state (pair_iff.mp close)
  · intro ok
    unfold resume
    cases ok with
    | busy state | stopped state => rw [state]
    | before state closed => rw [state];dsimp only;rw [close_iff.mpr closed];rfl
    | after state closed => rw [state];dsimp only;rw [pair_iff.mpr closed];rfl
    | begin state run | again state run => rw [state];dsimp only;rw [run];rfl

theorem Resumed.unique {other} (run : Resumed m h q out) (two : Resumed m h q other) :
    out = other := Option.some.inj ((resume_iff.mpr run).symm.trans (resume_iff.mpr two))

theorem immediate_sound (ok : immediate m.prototype h q = some out) :
    Resumed m h q out := by
  unfold immediate at ok
  cases state : h.extra.phase <;> rw [state] at ok <;> cases ok
  · exact .busy state
  · exact .stopped state

theorem reenter_before (m : Machine S) (h : Memory S) (q : Request) :
    Resumed m (phase h .completed) q (completed m.prototype (phase h .completed)) :=
  .stopped rfl

theorem reenter_after (m : Machine S) (h : Memory S) (q : Request) :
    Resumed m (phase h .executing) q (.typeError,phase h .executing) := .busy rfl

theorem completed_once (proto : ObjectId) (h : Memory S) :
    ∃ i t, completed proto h = (.normal (.object i),t) ∧
      IteratorResult.Created h proto .undef true i t ∧ t.extra = h.extra :=
  ⟨_,_,rfl,IteratorResult.created _ _ _ _,rfl⟩

theorem completed_stays {h : Memory S} (endState : h.extra.phase = .completed)
    (ran : Resumed m h q out) :
    out.2.extra.phase = .completed ∧ out.2.extra.data = h.extra.data ∧
    ∃ i, out.1 = .normal (.object i) ∧
      IteratorResult.Created h m.prototype .undef true i out.2 := by
  cases ran.unique (.stopped endState)
  exact ⟨endState,rfl,_,rfl,IteratorResult.created _ _ _ _⟩

theorem finish_closes (proto : ObjectId) (z : Closing S) :
    (finishClose proto z).2.extra.phase = .completed ∧
    (finishClose proto z).2.extra.data = z.2.extra.data := by
  obtain ⟨exit,t⟩ := z
  cases exit <;> exact ⟨rfl,rfl⟩

theorem returned_completed (ran : Resumed m h .leave out)
    (available : h.extra.phase ≠ .executing) : out.2.extra.phase = .completed := by
  cases ran with
  | busy active => exact False.elim (available active)
  | stopped ended => exact ended
  | before _ _ | after _ _ => exact (finish_closes _ _).1

theorem abrupt_completes {e : Value} (proto : ObjectId) (h : Memory S) :
    finish proto (.throwValue e,h) = (.throwValue e,phase h .completed) ∧
    finish proto (.typeError,h) = (.typeError,phase h .completed) := ⟨rfl,rfl⟩

end Helper

end JsProof.Objects.Iteration
