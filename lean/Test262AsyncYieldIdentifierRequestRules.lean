import Test262AsyncYieldIdentifier
import Test262AsyncEdgeComplete
import Test262PromiseSpecTheorems

/-!
Relational request boundaries for the nested identifier cases.
Each request first pulls a reply and awaits it. The reaction can
complete only the last emitted slot, before the next Await.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncYieldIdentifier
open Async (Outcome unitResult)

inductive Begin (f : Nat) (s : State) : State → Ops → Prop
  | empty : s.remaining = [] → Begin f s s []
  | awaitReply {a rest c r} : s.remaining = a :: rest → pull s.here a = some (c,r) →
      Begin f s {s with here := c,remaining := rest,emitted := s.emitted ++ [r]}
        [.alloc,.settle f (.fulfilled r.value),.on f (.resume s.emitted.length)]

theorem begin_iff {f s t ops} : beginRequest f s = some (t,ops) ↔ Begin f s t ops := by
  constructor
  · intro h
    rw [beginRequest] at h
    cases eq : s.remaining with
    | nil => rw [eq] at h; cases h; exact .empty eq
    | cons a rest =>
      rw [eq] at h
      obtain ⟨⟨_,_⟩,step,h⟩ := AsyncEdge.bind_some h
      cases h
      exact .awaitReply eq step
  · intro h
    cases h with
    | empty eq => rw [beginRequest,eq]; rfl
    | awaitReply eq step =>
      rw [beginRequest,eq]
      dsimp only
      rw [step]
      rfl

inductive Initial (p : Program) : State → Ops → Prop
  | start {s ops} : Begin (if p.first.isSome then 5 else 7) (initial p) s ops →
      p.valid = true → s.here.count = p.calls → Initial p s (registration p ++ ops)

theorem initial_iff {p t ops} : launch p = some (t,ops) ↔ Initial p t ops := by
  constructor
  · intro h
    obtain ⟨⟨_,_⟩,step,h⟩ := AsyncEdge.bind_some h
    obtain ⟨_,ok,h⟩ := AsyncEdge.bind_some h
    cases h
    have both := Bool.and_eq_true _ _ |>.mp (AsyncEdge.guard_true ok)
    exact .start (begin_iff.mp step) both.1 (of_decide_eq_true both.2)
  · rintro ⟨step,valid,calls⟩
    rw [launch]
    dsimp only [bind,Option.bind]
    rw [begin_iff.mpr step]
    dsimp only [bind,Option.bind]
    rw [valid,calls,decide_eq_true (rfl : p.calls = p.calls)]
    rfl

inductive Resume (f : Nat) (s : State) (i : Nat) : Async.Value → State → Ops → Prop
  | settle {r t ops} : atIndex i s.emitted = some r → s.emitted.length = i+1 →
      Begin f s t ops → Resume f s i r.value t (.settle i (.fulfilled (packet i)) :: ops)

theorem resume_iff {f s i v t ops} : resume f s i v = some (t,ops) ↔ Resume f s i v t ops := by
  constructor
  · intro h
    obtain ⟨r,slot,h⟩ := AsyncEdge.bind_some h
    obtain ⟨_,ok,h⟩ := AsyncEdge.bind_some h
    obtain ⟨⟨_,_⟩,step,h⟩ := AsyncEdge.bind_some h
    cases h
    obtain ⟨last,same⟩ := (Bool.and_eq_true _ _).mp (AsyncEdge.guard_true ok)
    have eq := (Async.Value.same_iff ..).mp same
    subst v
    exact .settle slot (Nat.eq_of_beq_eq_true last) (begin_iff.mp step)
  · rintro ⟨slot,last,step⟩
    rw [resume,slot]
    dsimp only [bind,Option.bind]
    rw [last,AsyncEdge.allowed (by rw [Bool.and_eq_true]; exact ⟨Nat.beq_refl _,(Async.Value.same_iff ..).mpr rfl⟩)]
    dsimp only [bind,Option.bind]
    rw [begin_iff.mpr step]
    rfl

end JsProof.Test262.AsyncYieldIdentifier
