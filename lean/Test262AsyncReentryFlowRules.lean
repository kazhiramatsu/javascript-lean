import Test262AsyncReentryStartRules

/-!
A nested return awaits its argument. A throw rejects the inner
request immediately. The two paths still settle the outer request first.
Only a completed generator may drain later requests synchronously.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncReentry
open Async (Outcome unitResult)

open AsyncGeneratorQueue (Response Continuation Step Cursor beginRequest resume)
open AsyncGeneratorRequests (Buffer ended)
open Values (Datum)

inductive Finish (s : Actor) (f id : Nat) : Step → Actor → List Op → Prop
  | pause {v k} : Finish s f id ⟨.pause (.scalar v) k,none⟩ s
      [.alloc,.settle f (.fulfilled (.scalar v)),.on f (.awaitValue id k)]
  | close {r rest} : s.queue.pending = id :: rest →
      Finish s f id ⟨.answer .completed r,none⟩
        {s with phase := .completed,queue := (s.queue.reply id r rest).close}
        (.settle id (r.result id) :: rest.map (fun i => .settle i (.fulfilled (.object (2*i+2)))))

theorem finish_iff {s f id step t ops} :
    finish s f id step = some (t,ops) ↔ Finish s f id step t ops := by
  constructor
  · intro h
    obtain ⟨cmd,caught⟩ := step
    cases cmd with
    | pause value k =>
      cases value <;> cases caught <;> cases h
      exact .pause
    | answer cursor r =>
      cases cursor with
      | completed =>
        cases caught with
        | some => cases h
        | none =>
          rw [finish] at h
          cases hd : s.queue.pending with
          | nil => rw [hd] at h; cases h
          | cons x xs =>
            rw [hd] at h
            obtain ⟨_,same,ok⟩ := AsyncEdge.bind_some h
            have eq : id = x := AsyncEdge.guard_true same
            subst x
            cases ok
            exact .close hd
      | _ => cases h
  · intro h
    cases h with
    | pause => rfl
    | close hd => exact finish_reply hd f _

inductive Yielded (s : Actor) (f : Nat) (i : Interrupt) (first : Response) :
    Actor → List Op → Prop
  | supply {rest t ops} : s.queue.pending = 0 :: 1 :: rest →
      Finish {s with queue := s.queue.reply 0 first (1::rest)} f 1
        (beginRequest 1 (.body .propagate) i.request) t ops →
      Yielded s f i first t (.settle 0 (first.result 0) :: ops)

theorem yielded_iff {s f i first t ops} (tail : Tail) :
    yielded s f i tail first = some (t,ops) ↔ Yielded s f i first t ops := by
  constructor
  · intro h
    unfold yielded at h
    cases hd : s.queue.pending with
    | nil => rw [hd] at h; cases h
    | cons x xs =>
      cases xs with
      | nil => rw [hd] at h; cases h
      | cons y ys =>
        rw [hd] at h
        obtain ⟨_,both,h⟩ := AsyncEdge.bind_some h
        have eq : x = 0 ∧ y = 1 := AsyncEdge.guard_true both
        obtain ⟨rfl,rfl⟩ := eq
        obtain ⟨⟨_,_⟩,step,h⟩ := AsyncEdge.bind_some h
        cases h
        rw [tail_skipped] at step
        exact .supply hd (finish_iff.mp step)
  · rintro ⟨hd,step⟩
    rw [yielded,hd]
    dsimp only
    rw [AsyncEdge.allowed (And.intro rfl rfl),tail_skipped,finish_iff.mpr step]
    rfl

inductive Continue (p : Program) (f : Nat) (s : Actor) (id : Nat) :
    Step → Actor → List Op → Prop
  | final {step t ops} : Finish s f id step t ops → Continue p f s id step t ops
  | nested {v i tail a b first t ops} : p = .nested v i tail a b →
      Yielded s f i first t ops →
      Continue p f s id ⟨.answer (.body .propagate) first,none⟩ t ops

theorem continue_iff {p f s id k r t ops} :
    continueAt p f s id k r = some (t,ops) ↔ Continue p f s id (resume id k r) t ops := by
  unfold continueAt
  dsimp only
  generalize resume id k r = step
  constructor
  · intro h
    obtain ⟨cmd,caught⟩ := step
    cases cmd with
    | pause => exact .final (finish_iff.mp h)
    | answer cursor r =>
      cases cursor with
      | body cleanup =>
        cases cleanup with
        | propagate =>
          cases caught with
          | some => cases h
          | none =>
            cases p with
            | nested => exact .nested rfl ((yielded_iff _).mp h)
            | _ => cases h
        | _ => cases h
      | _ => exact .final (finish_iff.mp h)
  · intro h
    cases h with
    | final h =>
      have done := finish_iff.mpr h
      cases h <;> exact done
    | nested eq h =>
      subst p
      exact (yielded_iff _).mpr h

inductive LastRequest (s : Actor) (id : Nat) : Actor → List Op → Prop
  | wait : s.phase = .executing →
      LastRequest s id {s with queue := s.queue.push id,seen := some .executing} [.alloc]
  | reply {t ops} : s.phase = .completed →
      Finish {s with queue := s.queue.push id,seen := some .completed} (id+1) id
        ⟨.answer .completed ended,none⟩ t ops →
      LastRequest s id t (.alloc :: ops)

theorem lastRequest_iff {s id t ops} :
    submitLast s id = some (t,ops) ↔ LastRequest s id t ops := by
  constructor
  · intro h
    cases ph : s.phase with
    | executing =>
      rw [submitLast,ph] at h
      cases h
      have wait := LastRequest.wait (id := id) ph
      rw [ph] at wait
      exact wait
    | completed =>
      rw [submitLast,ph] at h
      obtain ⟨⟨_,_⟩,step,h⟩ := AsyncEdge.bind_some h
      cases h
      exact .reply ph (finish_iff.mp step)
    | draining => rw [submitLast,ph] at h; cases h
  · intro h
    cases h with
    | wait ph => rw [submitLast,ph]; rfl
    | reply ph step =>
      have h := finish_iff.mpr step
      rw [ph] at h
      rw [submitLast,ph]
      dsimp only
      change (finish _ _ _ ⟨.answer .completed ended,none⟩ >>= _) = _
      rw [h]
      rfl

end JsProof.Test262.AsyncReentry
