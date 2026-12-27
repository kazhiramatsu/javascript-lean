import Test262PromiseBarrierExec

/-!
The script relation orders an initial observation phase, construction, iterator consumption, exhaustion, and the saved callbacks called after the combinator returns. A successful script preserves the history invariant over all three phases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBarrier
open Async (bind_some)

theorem bind_ok {α β : Type} (a : α) (k : α → Option β) : (some a >>= k) = k a := rfl

inductive Runs (f : File) : World → List Command → World → Prop where
  | empty (w : World) : Runs f w [] w
  | cons {w t u : World} {x : Command} {xs : List Command} :
    w.step f x = some t → Runs f t xs u → Runs f w (x :: xs) u

theorem Runs.eval {f : File} {w t : World} {xs : List Command} (h : Runs f w xs t) :
    commands f xs w = some t := by
  induction h with
  | empty => rfl
  | cons step _ ih => rw [commands,step]; exact ih

theorem commands_iff {f : File} {w t : World} {xs : List Command} :
    commands f xs w = some t ↔ Runs f w xs t := by
  refine ⟨?_,Runs.eval⟩
  induction xs generalizing w with
  | nil => intro e; cases e; exact .empty _
  | cons x xs ih =>
    intro h
    rw [commands] at h
    obtain ⟨_,step,rest⟩ := bind_some h
    exact .cons step (ih rest)

inductive Loop (f : File) : World → List (List Command) → World → Prop where
  | done {w t : World} : w.exitLoop f = some t → Loop f w [] t
  | next {w s t u : World} {x : List Command} {xs : List (List Command)} :
    w.pull f = some s → Runs f s x t → Loop f {t with localIndex := none} xs u →
    Loop f w (x :: xs) u

theorem Loop.eval {f : File} {w t : World} {items : List (List Command)}
    (h : Loop f w items t) : iterate f items w = some t := by
  induction h with
  | done exit => exact exit
  | next step run _ ih =>
    rw [iterate,step]
    simp only [bind_ok,run.eval]
    exact ih

theorem iterate_iff {f : File} {w t : World} {items : List (List Command)} :
    iterate f items w = some t ↔ Loop f w items t := by
  refine ⟨?_,Loop.eval⟩
  induction items generalizing w with
  | nil => exact Loop.done
  | cons x xs ih =>
    intro h
    rw [iterate] at h
    obtain ⟨_,step,more⟩ := bind_some h
    obtain ⟨_,run,rest⟩ := bind_some more
    exact .next step (commands_iff.mp run) (ih rest)

theorem Aligned.step {f : File} {w t : World} {x : Command} (a : Aligned f w)
    (h : w.step f x = some t) : Aligned f t := by
  cases x with
  | observe obs => exact a.verify (arg := none) (tests := [obs]) h
  | increment second =>
    cases second <;> cases h <;> exact a.same rfl rfl
  | save key reject =>
    rw [World.step] at h
    obtain ⟨_,_,eq⟩ := bind_some h
    cases eq
    exact a.same rfl rfl
  | call target value check =>
    rw [World.step] at h
    obtain ⟨fn,_,more⟩ := bind_some h
    obtain ⟨⟨out,result⟩,ran,eq⟩ := bind_some more
    have good := a.invoke ran
    cases check <;> cases result <;> cases eq <;> exact good.same rfl rfl

theorem Runs.aligned {f : File} {w t : World} {xs : List Command}
    (h : Runs f w xs t) (a : Aligned f w) : Aligned f t := by
  induction h with
  | empty => exact a
  | cons first _ ih => exact ih (a.step first)

theorem Aligned.pull {f : File} {w t : World} (a : Aligned f w)
    (h : w.pull f = some t) : Aligned f t := by
  have before := (a.log (.next w.cursor)).log (.identity w.cursor)
  unfold World.pull at h
  obtain ⟨out,p,eq⟩ := bind_some h
  have ready : Aligned f out := by
    unfold World.adjust at p
    cases m : f.method.aggregate <;> rw [m] at p
    · cases p; exact before
    · exact before.change (c := .reserve) p
  cases eq
  exact ready.same rfl rfl

theorem Aligned.exitLoop {f : File} {w t : World} (a : Aligned f w)
    (h : w.exitLoop f = some t) : Aligned f t := by
  have before := a.log .done
  unfold World.exitLoop at h
  obtain ⟨out,p,eq⟩ := bind_some h
  have ready : Aligned f out := by
    unfold World.adjust at p
    cases m : f.method.aggregate <;> rw [m] at p
    · cases p; exact before
    · exact before.change (c := .close) p
  cases eq
  exact ready.same rfl rfl

theorem Loop.aligned {f : File} {w t : World} {items : List (List Command)}
    (h : Loop f w items t) (a : Aligned f w) : Aligned f t := by
  induction h with
  | done exit => exact a.exitLoop exit
  | next pull run _ ih => exact ih ((run.aligned (a.pull pull)).same rfl rfl)

structure Evaluated (f : File) (t : World) : Prop where
  stages : ∃ a b, Verified {} f.method none f.before a ∧ Loop f a.construct f.items b ∧
    Runs f b f.after t

theorem execute_iff {f : File} {t : World} : f.execute = some t ↔ Evaluated f t := by
  constructor
  · intro h
    unfold File.execute at h
    obtain ⟨a,pre,more⟩ := bind_some h
    obtain ⟨b,during,post⟩ := bind_some more
    exact ⟨a,b,verify_iff.mp pre,iterate_iff.mp during,commands_iff.mp post⟩
  · intro h
    obtain ⟨a,b,pre,during,post⟩ := h.stages
    unfold File.execute
    rw [verify_iff.mpr pre]
    simp only [bind_ok,during.eval]
    exact post.eval

theorem Evaluated.aligned {f : File} {t : World} (h : Evaluated f t) : Aligned f t := by
  obtain ⟨_,_,pre,during,post⟩ := h.stages
  have start := (Aligned.initial f).verify (verify_iff.mpr pre)
  exact post.aligned (during.aligned (start.same rfl rfl))

end JsProof.Test262.PromiseBarrier
