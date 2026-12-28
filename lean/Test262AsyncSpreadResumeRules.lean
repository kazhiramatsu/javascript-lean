import Test262AsyncSpread
import Test262AsyncEdgeComplete
import Test262PromiseSpecTheorems

/-!
Command-level semantics for releasing a generator reply and starting a new request. Both queues and the wrapper identity remain observable.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncSpread
open Async (Outcome unitResult)

open AsyncEdge (bind_some guard_true allowed)

/-- A completed Yield either has no successor or resumes the next request
before any queued reaction can run. Each resumed value is a non-thenable
in this fragment. -/
inductive Continue (fresh : Nat) (d : Data) (resolve : Op) : Data → List Op → Prop
  | stop : d.pending = [] → Continue fresh d resolve d [resolve]
  | more {next rest p} : d.pending = next :: rest → resume d.pause.frame next.argument = some p →
      Continue fresh d resolve {d with pause := p}
        [resolve,.alloc,.settle fresh (.fulfilled p.value.value),.on fresh (.warm next.id)]

variable {p : Program} {fresh id dest : Nat} {d t : Data} {ops : List Op} {r : Outcome}

theorem continue_iff {resolve} :
    continueQueued fresh d resolve = some (t,ops) ↔ Continue fresh d resolve t ops := by
  unfold continueQueued
  constructor
  · intro h
    cases q : d.pending with
    | nil =>
      rw [q] at h
      cases h
      exact .stop q
    | cons next rest =>
      rw [q] at h
      obtain ⟨_,step,last⟩ := bind_some h
      cases last
      have actual := Continue.more (fresh := fresh) (resolve := resolve) q step
      rw [q] at actual
      exact actual
  · intro h
    cases h with
    | stop eq => rw [eq]; rfl
    | more eq step =>
      rw [eq]
      simp only [step]
      rfl

inductive Complete (fresh : Nat) (d : Data) : Nat → Outcome → Data → List Op → Prop
  | release {current rest t ops} : d.pending = current :: rest →
      Continue fresh {d with pending := rest, replied := d.replied ++ [⟨current.id,d.pause.value,false⟩]}
        (.settle current.id (.fulfilled (.object (8 + current.id)))) t ops →
      Complete fresh d current.id (.fulfilled d.pause.value.value) t ops

theorem complete_iff :
    complete fresh d id r = some (t,ops) ↔ Complete fresh d id r t ops := by
  unfold complete
  constructor
  · intro h
    cases q : d.pending with
    | nil => rw [q] at h; cases h
    | cons current rest =>
      rw [q] at h
      obtain ⟨_,ok,next⟩ := bind_some h
      obtain ⟨rfl,rfl⟩ := guard_true ok
      exact .release q (continue_iff.mp next)
  · intro h
    cases h with
    | release eq rest =>
      rw [eq]
      dsimp only
      rw [allowed (And.intro rfl rfl)]
      exact continue_iff.mpr rest

def Delivered (d : Data) (r : Outcome) (item : Reply) : Prop :=
  d.replied.getLast? = some item ∧ r = .fulfilled (.object (8 + item.id))

theorem delivered_iff {item} : delivered d r = some item ↔ Delivered d r item := by
  unfold delivered
  constructor
  · intro h
    obtain ⟨_,last,h⟩ := bind_some h
    obtain ⟨_,ok,done⟩ := bind_some h
    cases done
    exact ⟨last,guard_true ok⟩
  · rintro ⟨last,rfl⟩
    rw [last]
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [allowed (show Outcome.fulfilled (.object (8 + item.id)) = .fulfilled item.wrapper from rfl)]
    rfl

inductive Handoff (fresh : Nat) (d : Data) (dest : Nat) (r : Outcome) : Data → List Op → Prop
  | call {previous pause} : Delivered d r previous → d.pending = [] →
      resume d.pause.frame previous.value = some pause →
      Handoff fresh d dest r {d with
        pause := pause
        issued := d.issued ++ [⟨fresh,previous.value⟩]
        pending := [⟨fresh,previous.value⟩]}
        [.alloc,.alloc,.settle (fresh+1) (.fulfilled pause.value.value),.on (fresh+1) (.warm fresh),
          .alloc,.on fresh (.check (fresh+2)),.alloc,.on (fresh+2) (.done (fresh+3)),
          .settle dest unitResult]

theorem handoff_iff :
    handoff fresh d dest r = some (t,ops) ↔ Handoff fresh d dest r t ops := by
  unfold handoff
  constructor
  · intro h
    obtain ⟨prev,delivered,h⟩ := bind_some h
    obtain ⟨_,ok,h⟩ := bind_some h
    obtain ⟨_,more,done⟩ := bind_some h
    have eq : d.pending.isEmpty = true := guard_true ok
    cases done
    exact .call (delivered_iff.mp delivered) (List.isEmpty_iff.mp eq) more
  · intro h
    cases h with
    | call prev empty more =>
      rw [delivered_iff.mpr prev,empty,allowed (show ([] : List Request).isEmpty = true from rfl)]
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [more]
      rfl

end JsProof.Test262.AsyncSpread
