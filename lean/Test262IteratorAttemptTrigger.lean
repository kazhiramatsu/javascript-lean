import Test262IteratorAttemptTrace

/-!
Relate the original first-call test to an actual invocation and its
resizing transition. A successful or caught call consumes the trigger.
Every later invocation preserves the same post-attempt buffer.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load)
open TypedArrayResize (format)
open IteratorResize (Buffer Region owner)
open ArrayCallback (Method Invocation Trail)
open IteratorResizeCallback (State Memory Plan callbackId initial operations)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat)
open Assign (lengthKey indexKey)

open ArrayCallback (Event Progress Prefix)

variable {q : Frame} {h t : Memory} {s u : Progress} {pos endPos : Nat}

theorem history (bound : q.size ≤ 3) (path : Prefix q.loop h s pos t u endPos) :
    ∃ vs, t.extra = h.extra.feed q.change vs := by
  induction path with
  | empty => exact ⟨[],rfl⟩
  | @more _ _ _ step _ _ _ _ inside tick _ _ ih =>
    obtain ⟨xs,same⟩ := ih
    rw [same,tick_update bound inside tick]
    cases arg : q.observation step.event with
    | none => exact ⟨xs,rfl⟩
    | some v => exact ⟨v::xs,rfl⟩

theorem prior (bound : q.size ≤ 3)
    (path : Prefix q.loop q.start q.loop.begin 0 h s pos) :
    h.extra.resized = true ↔ 0 < h.extra.logRev.length := by
  obtain ⟨vs,same⟩ := history bound path
  rw [same,q.fresh.2,IteratorResizeCallback.State.reached,
    ← List.length_reverse (as:=(({} : State).feed q.change vs).logRev),
    IteratorResizeCallback.State.chronological]
  change (false = true ∨ 0 < 1 ∧ 1 ≤ 0 + vs.length) ↔ 0 < vs.length
  rw [Nat.zero_add]
  constructor
  · rintro (bad | ⟨_,ok⟩)
    · cases bad
    · exact ok
  · exact fun ok => .inr ⟨by decide,ok⟩

theorem Physical.callback {e limit first last} (p : Physical q e limit first last)
    {z} (bound : q.size ≤ 3) (steps : ArrayCallback.Executes q.ops q.before q.request z)
    {ev : Event} (recorded : ev ∈ z.events) {fn} (called : ev.call = some fn) :
    ∃ (h : Memory) (step : ArrayCallback.Tick State) (idx : Datum) (s : Progress) (pos : Nat),
      Prefix q.loop q.start q.loop.begin 0 h s pos ∧ pos < q.size ∧
      q.loop.tick h s pos = some step ∧ step.event = ev ∧
      fn.callback = q.callback ∧ indexArg q.method.folds fn.args = some idx ∧
      step.heap.extra = h.extra.push q.change idx ∧
      phase first last step.heap = last ∧
      (if h.extra.logRev.length = 0 then
          Resizable.Resize 0 (phase first last h) (q.attempt.size*e.bytes) q.allowed
            (q.allowed,phase first last step.heap)
        else phase first last h = last) := by
  obtain ⟨h,s,pos,step,path,inside,tick,rfl⟩ := (traverses bound steps).locate recorded
  obtain ⟨_,_,_,_,_,run,_⟩ := ArrayCallback.actual_invocation tick called
  obtain ⟨idx,who,arg,_⟩ := invoked (q:=q) run
  have update := tick_update bound inside tick
  rw [Frame.observation,called] at update
  change step.heap.extra = IteratorResizeCallback.advance _ _ (indexArg q.method.folds fn.args) at update
  rw [arg] at update
  have ready := prior bound path
  have used : phase first last step.heap = last := by
    rw [phase,update]
    apply ite_eq_left
    change (h.extra.resized || decide (h.extra.logRev.length + 1 = 1)) = true
    cases len : h.extra.logRev.length with
    | zero => cases h.extra.resized <;> rfl
    | succ n =>
      rw [ready.mpr (by rw [len];exact Nat.zero_lt_succ _)]
      rfl
  refine ⟨h,step,idx,s,pos,path,inside,tick,rfl,who,arg,update,used,?_⟩
  rw [used]
  split
  · next empty =>
    have unused : h.extra.resized ≠ true :=
      fun hit => Nat.not_lt_of_ge (Nat.le_of_eq empty) (ready.mp hit)
    rw [phase,ite_eq_right unused]
    exact p.attempt
  · next nonzero =>
    rw [phase,ite_eq_left (ready.mpr (Nat.pos_of_ne_zero nonzero))]
end JsProof.Test262.IteratorAttempt
