import Test262PromiseBarrierGateProof

/-!
A reverse log retains every reservation, completion and duplicate. For arbitrary histories the publication list is either empty or a singleton agreeing with the final array in element order. Later calls cannot mutate any already chosen value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBarrier
structure Tape where
  now : Gate := {}
  log : List (Change × Signal) := []
  deriving Repr

def Tape.record (p : Tape) (c : Change) (t : Gate) (s : Signal) : Tape :=
  ⟨t,(c,s) :: p.log⟩

inductive Tracked : Tape → Prop where
  | initial : Tracked {}
  | extend {p : Tape} {c : Change} {t : Gate} {s : Signal} :
    Tracked p → Step p.now c t s → Tracked (p.record c t s)

def Tape.advance (p : Tape) (c : Change) : Option (Tape × Signal) := do
  let (t,s) ← p.now.next c
  return (p.record c t s,s)

theorem Tape.advance_iff {p q : Tape} {c : Change} {s : Signal} :
    p.advance c = some (q,s) ↔ Step p.now c q.now s ∧ q = p.record c q.now s := by
  constructor
  · intro h
    cases e : p.now.next c with
    | none => simp [advance,e] at h
    | some z =>
      obtain ⟨t,v⟩ := z
      simp [advance,e] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨next_iff.mp e,rfl⟩
  · rintro ⟨h,r⟩
    simp [advance,h.eval]
    exact r.symm

theorem Tracked.advanced {p q : Tape} {c : Change} {s : Signal} (old : Tracked p)
    (h : p.advance c = some (q,s)) : Tracked q := by
  obtain ⟨step,eq⟩ := Tape.advance_iff.mp h
  exact eq.symm ▸ (Tracked.extend old step)

def publications : List (Change × Signal) → List (List Answer)
  | [] => []
  | (_,.publish ys) :: tail => ys :: publications tail
  | _ :: tail => publications tail

theorem Tracked.account {p : Tape} (tr : Tracked p) :
    (publications p.log).length = p.now.sent := by
  induction tr with
  | initial => rfl
  | @extend p c t s _ step ih =>
    have k := step.account
    rw [← ih] at k
    cases s <;> exact k

theorem Tracked.present {p : Tape} (tr : Tracked p) {ys : List Answer}
    (member : ys ∈ publications p.log) :
    p.now.remaining = 0 ∧ p.now.looping = false ∧ p.now.slots = ys.map some := by
  induction tr with
  | initial => cases member
  | @extend p c t s _ step ih =>
    have old : ys ∈ publications p.log → t.remaining = 0 ∧ t.looping = false ∧
        t.slots = ys.map some := by
      intro seen
      have prev := ih seen
      rw [(step.after_exit prev.1).1]
      exact prev
    cases s with
    | wait | duplicate => exact old member
    | publish xs =>
      cases member with
      | head => exact step.publication.2
      | tail _ mem => exact old mem

theorem Tracked.exact {p : Tape} (tr : Tracked p) :
    (publications p.log = [] ∧ p.now.remaining ≠ 0) ∨
    (∃ ys : List Answer, publications p.log = [ys] ∧ p.now.remaining = 0 ∧
      p.now.looping = false ∧ p.now.slots = ys.map some) := by
  have k := tr.account
  cases e : publications p.log with
  | nil =>
    refine .inl ⟨rfl,?_⟩
    intro zero
    unfold Gate.sent at k
    rw [e,zero] at k
    cases k
  | cons ys tail =>
    have facts := tr.present (ys := ys) (by rw [e]; exact .head _)
    cases tail with
    | nil => exact .inr ⟨ys,rfl,facts⟩
    | cons =>
      unfold Gate.sent at k
      rw [e,facts.1] at k
      cases k

inductive Follows : Gate → Gate → Prop where
  | refl (g : Gate) : Follows g g
  | move {g t u : Gate} {c : Change} {s : Signal} :
    Follows g t → Step t c u s → Follows g u

theorem Follows.preserves {g t : Gate} (path : Follows g t) {i : Nat} {v : Answer}
    (prior : slot g.slots i = some (some v)) :
    slot t.slots i = some (some v) := by
  induction path with
  | refl => exact prior
  | move _ step ih => exact step.stable ih

theorem Follows.repeated {g t : Gate} (path : Follows g t) {i : Nat} {v : Answer}
    (prior : slot g.slots i = some (some v)) (next : Answer) :
    t.next (.set i next) = some (t,.duplicate) :=
  PromiseBarrier.repeated (path.preserves prior) next

theorem Follows.finished {g t : Gate} (path : Follows g t)
    (zero : g.remaining = 0) : t = g := by
  induction path with
  | refl => rfl
  | move _ step ih => exact (step.after_exit (ih.symm ▸ zero)).1.trans ih

end JsProof.Test262.PromiseBarrier
