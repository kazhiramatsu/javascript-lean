import ObjectIteratorConcatScan

/-!
ECMA-262 (2026) §§27.1.2.1.1–2, 27.1.3.2.1. Concatenation has an empty
[[UnderlyingIterators]] list. Returning before the first request cannot
open or close an input. A return at yield closes exactly the current
inner iterator. Both abrupt close and abrupt stepping set completed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Concat
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)
variable {S : Type}

open Helper (Cell Memory Segment Answer Request phase finish finishClose completed)

abbrev Response (S : Type) := List Input × Answer S

def emit (p : ObjectId) (out : Chunk S) : Response S :=
  (out.1,finish p out.2)

def resume (ops : Hooks (Cell S)) (p : ObjectId) (is : List Input) (h : Memory S) (q : Request) :
    Option (Response S) :=
  match h.extra.phase,q with
  | .executing,_ => some (is,.typeError,h)
  | .completed,_ => some ([],completed p h)
  | .suspendedStart,.leave => some ([],completed p (phase h .completed))
  | .suspendedStart,.next => (scan ops is (phase h .executing)).map (emit p)
  | .suspendedYield (some r),.next => (advance ops is (phase h .executing) r).map (emit p)
  | .suspendedYield (some r),.leave =>
    (close ops (phase h .executing) r.iterator (.normal ())).map fun z => ([],finishClose p z)
  | .suspendedYield none,_ => none

inductive Resumed (ops : Hooks (Cell S)) (p : ObjectId) (is : List Input) (h : Memory S) :
    Request → Response S → Prop where
  | busy (active : h.extra.phase = .executing) : Resumed ops p is h q (is,.typeError,h)
  | stopped (ended : h.extra.phase = .completed) : Resumed ops p is h q ([],completed p h)
  | before (start : h.extra.phase = .suspendedStart) :
      Resumed ops p is h .leave ([],completed p (phase h .completed))
  | start (fresh : h.extra.phase = .suspendedStart) (work : Scanned ops is (phase h .executing) chunk) :
      Resumed ops p is h .next (emit p chunk)
  | more (saved : h.extra.phase = .suspendedYield (some r))
      (work : Advanced ops is (phase h .executing) r chunk) :
      Resumed ops p is h .next (emit p chunk)
  | after (saved : h.extra.phase = .suspendedYield (some r))
      (close : Closed ops (phase h .executing) r.iterator (.normal ()) z) :
      Resumed ops p is h .leave ([],finishClose p z)

variable {ops : Hooks (Cell S)} {h t : Memory S} {p : ObjectId} {is : List Input} {q : Request}
  {out : Response S}

theorem resume_iff : resume ops p is h q = some out ↔ Resumed ops p is h q out := by
  constructor
  · intro ok
    unfold resume at ok
    cases state : h.extra.phase <;> rw [state] at ok
    case executing => cases ok;exact .busy state
    case completed => cases ok;exact .stopped state
    case suspendedStart =>
      cases q with
      | leave => cases ok;exact .before state
      | next =>
        obtain ⟨_,ran,rfl⟩ := Assign.map_some ok
        exact .start state (scan_iff.mp ran)
    case suspendedYield inner =>
      cases inner with
      | none => cases q <;> cases ok
      | some r =>
        cases q with
        | leave =>
          obtain ⟨_,ran,rfl⟩ := Assign.map_some ok
          exact .after state (close_iff.mp ran)
        | next =>
          obtain ⟨_,ran,rfl⟩ := Assign.map_some ok
          exact .more state (advance_iff.mp ran)
  · intro ok
    cases ok with
    | busy state | stopped state | before state => unfold resume;rw [state]
    | start state ran => unfold resume;rw [state,scan_iff.mpr ran];rfl
    | more state ran => unfold resume;rw [state];dsimp only;rw [advance_iff.mpr ran];rfl
    | after state ran => unfold resume;rw [state];dsimp only;rw [close_iff.mpr ran];rfl

theorem Resumed.unique {other} (a : Resumed ops p is h q out) (b : Resumed ops p is h q other) :
    out = other := Option.some.inj ((resume_iff.mpr a).symm.trans (resume_iff.mpr b))

theorem busy (ops : Hooks (Cell S)) (p : ObjectId) (is : List Input) (h : Memory S) (q : Request) :
    Resumed ops p is (phase h .executing) q (is,.typeError,phase h .executing) := .busy rfl

theorem early (ops : Hooks (Cell S)) (p : ObjectId) (is : List Input) (h : Memory S) :
    Resumed ops p is (phase h .suspendedStart) .leave ([],completed p (phase h .completed)) :=
  .before rfl

theorem stopped (done : h.extra.phase = .completed) (ran : Resumed ops p is h q out) :
    out.1 = [] ∧ out.2.2.extra.phase = .completed ∧ out.2.2.extra.data = h.extra.data ∧
      ∃ i, out.2.1 = .normal (.object i) ∧ IteratorResult.Created h p .undef true i out.2.2 := by
  cases ran.unique (.stopped done)
  exact ⟨rfl,done,rfl,_,rfl,IteratorResult.created _ _ _ _⟩

theorem closed (ran : Resumed ops p is h .leave out) (free : h.extra.phase ≠ .executing) :
    out.1 = [] ∧ out.2.2.extra.phase = .completed := by
  cases ran with
  | busy eq => exact False.elim (free eq)
  | stopped endState => exact ⟨rfl,endState⟩
  | before => exact ⟨rfl,rfl⟩
  | after => exact ⟨rfl,(Helper.finish_closes _ _).1⟩

theorem failed_step {r atOp reason}
    (saved : h.extra.phase = .suspendedYield (some r))
    (failure : Moved ops true r (phase h .executing) (.failed atOp reason,t)) :
    Resumed ops p is h .next ([],finish p (project r (.failed atOp reason,t))) ∧
      (finish p (project r (.failed atOp reason,t))).2 = phase t .completed := by
  refine ⟨.more saved (.failed failure),?_⟩
  cases reason <;> rfl

theorem fresh {v pending r} (ran : Resumed ops p is h .next
    (pending,finish p (.normal (some ⟨v,some r⟩),t))) :
    ∃ i u, Resumed ops p is h .next (pending,.normal (.object i),u) ∧
      IteratorResult.Created (phase t (.suspendedYield (some r))) p v false i u ∧
      t.node i = none ∧ u.extra.phase = .suspendedYield (some r) :=
  ⟨_,_,ran,IteratorResult.created _ _ _ _,t.allocate_fresh {},rfl⟩

end Concat

end JsProof.Objects.Iteration
