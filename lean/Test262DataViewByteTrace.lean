import Test262DataViewByteRules

/-! Every read sees exactly the preceding stores in the trace. The
read value is independent of every admissible choice of NaN encoding.
The final write history consists only of actual successful accesses. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewBytes
open Objects DataViews
open DataViewRange (State)

def advance : List Event → History → History
  | [],ws => ws
  | e :: tail,ws => advance tail (e.commit ws)

inductive Executed : History → List Event → History → Prop where
  | nil : Executed start [] start
  | cons {e : Event} {s : State} {prior : History} {rest : List Event} {final : History} :
      e.Valid s prior → Executed (e.commit prior) rest final →
      Executed prior (e :: rest) final

variable {events earlier later : List Event} {before after : History} {e : Event}
    {a : Access} {w : Update} {v : V} {p : Program} {h t : World} {pick : Encoding}

theorem Runs.effects (ok : Runs h p events t) : Executed h.writes events t.writes := by
  induction ok with
  | nil => exact .nil
  | cons first _ ih =>
    cases first with
    | bind | factory => exact ih
    | invoke seen _ | test seen _ =>
      refine .cons seen.effects.2 ?_
      rw [← seen.effects.1]
      exact ih

theorem Executed.final (ok : Executed before events after) :
    after = advance events before := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem Executed.includes (ok : Executed before events after) {w : Update}
    (member : w ∈ before) : w ∈ after := by
  induction ok with
  | nil => exact member
  | @cons e _ _ _ _ _ _ ih =>
    apply ih
    cases e with
    | wrote => exact .tail _ member
    | _ => exact member

theorem Executed.justified (ok : Executed before events after) (member : w ∈ after) :
    w ∈ before ∨ ∃ a, Event.wrote a w ∈ events ∧ a.update = some w := by
  induction ok with
  | nil => exact .inl member
  | @cons e _ _ _ _ valid _ ih =>
    rcases ih member with present | ⟨a,later,updated⟩
    · cases e with
      | wrote a change =>
        cases present with
        | head => exact .inr ⟨a,.head _,valid.2⟩
        | tail _ old => exact .inl old
      | _ => exact .inl present
    · exact .inr ⟨_,.tail _ later,updated⟩

theorem Executed.valid (ok : Executed before events after) (old : ∀ w ∈ before, w.Valid) :
    ∀ w ∈ after, w.Valid := by
  intro w seen
  rcases ok.justified seen with prior | ⟨_,_,updated⟩
  · exact old w prior
  · exact (Access.updated updated).2.2.2.1

theorem Executed.fragment (ok : Executed before (earlier ++ e::later) after) :
    (∃ s, e.Valid s (advance earlier before)) ∧
    Executed (advance earlier before) (e::later) after := by
  induction earlier generalizing before with
  | nil =>
    refine ⟨?_,ok⟩
    cases ok with
    | cons valid _ => exact ⟨_,valid⟩
  | cons x xs ih =>
    cases ok with
    | cons _ rest => exact ih rest

theorem Executed.read_at (ok : Executed before (earlier ++ .read a v::later) after)
    (allowed : Admits pick after) :
    (∃ s, InBounds s a) ∧ a.op.write = false ∧
    a.op.format.decode (a.span.read (replay pick (advance earlier before))) = v := by
  obtain ⟨⟨s,safe,no,observed⟩,suffix⟩ := ok.fragment
  have localPick : Admits pick (advance earlier before) :=
    fun _ member => allowed _ (suffix.includes member)
  exact ⟨⟨s,safe⟩,no,inspect_exact localPick observed⟩

theorem advance_append (xs : List Event) (ys : List Event) (ws : History) :
    advance (xs ++ ys) ws = advance ys (advance xs ws) := by
  induction xs generalizing ws with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem Executed.write_at (ok : Executed before (earlier ++ .wrote a w::later) after) :
    (∃ s, InBounds s a) ∧ a.update = some w ∧ w.Valid ∧ w ∈ after ∧
    ∀ pick, Stores a.span (pick w) (replay pick (advance earlier before))
      (replay pick (advance (earlier ++ [.wrote a w]) before)) := by
  obtain ⟨⟨s,safe,updated⟩,suffix⟩ := ok.fragment
  obtain ⟨_,same,_,valid,_⟩ := Access.updated updated
  have member : w ∈ after := by
    cases suffix with
    | cons _ tail => exact tail.includes (.head _)
  refine ⟨⟨s,safe⟩,updated,valid,member,fun pick => ?_⟩
  rw [advance_append,← same]
  exact recorded ..

theorem Executed.failed_at {why : Failure}
    (_ : Executed before (earlier ++ .failed why::later) after) :
    advance (earlier ++ [.failed why]) before = advance earlier before := by
  rw [advance_append]
  rfl

end JsProof.Test262.DataViewBytes
