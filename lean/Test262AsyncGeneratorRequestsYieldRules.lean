import Test262AsyncGeneratorRequests
import Test262PromiseSpecTheorems

/-!
One generator step either stops, closes outstanding requests or suspends
on the first request. Completion of an awaited expression resumes exactly
that request and schedules its iterator result before the next step.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorRequests
open Async (Outcome unitResult)

inductive Suspend (s : Stream) (fresh id slot : Nat) : YieldExpr → Stream → Ops → Prop
  | later : Suspend s fresh id slot .later {s with resolver := some fresh}
      [.alloc,.on fresh (.resume slot id)]
  | immediate {v} : Suspend s fresh id slot (.literal v) s
      [.alloc,.settle fresh (.fulfilled (.scalar v)),.on fresh (.resume slot id)]
  | increment : Suspend s fresh id slot .increment {s with counter := s.counter+1}
      [.alloc,.settle fresh (.fulfilled (scalar (s.counter+1))),.on fresh (.resume slot id)]

theorem suspend_iff {s : Stream} {f id slot e t ops} :
    s.suspend f id slot e = (t,ops) ↔ Suspend s f id slot e t ops := by
  constructor
  · intro h
    cases e <;> cases h
    · exact .immediate
    · exact .later
    · exact .increment
  · intro h
    cases h <;> rfl

inductive Pump (s : Stream) (fresh : Nat) : Stream → Ops → Prop
  | idle : s.buffer.pending = [] → Pump s fresh {s with executing := false} []
  | close {id ids} : s.buffer.pending = id :: ids → s.code = [] →
      Pump s fresh {s with executing := false,buffer := s.buffer.close}
        (s.buffer.pending.map fun n => .settle n (.fulfilled (.object (2*n+2))))
  | more {id ids slot e rest t ops} : s.buffer.pending = id :: ids → s.code = (slot,e) :: rest →
      Suspend {s with code := rest,executing := true} fresh id slot e t ops → Pump s fresh t ops

theorem pump_iff {s : Stream} {f t ops} : s.pump f = (t,ops) ↔ Pump s f t ops := by
  constructor
  · intro h
    unfold Stream.pump at h
    cases ids : s.buffer.pending with
    | nil =>
      rw [ids] at h
      cases h
      exact .idle ids
    | cons id tail =>
      cases code : s.code with
      | nil =>
        rw [ids,code] at h
        have h' : ({s with executing := false,buffer := s.buffer.close},
            s.buffer.pending.map fun n => settle n ended) = (t,ops) := by rw [ids,code]; exact h
        cases h'
        exact .close ids code
      | cons pair rest =>
        obtain ⟨slot,e⟩ := pair
        rw [ids,code] at h
        exact .more ids code (suspend_iff.mp h)
  · intro h
    cases h with
    | idle ids => rw [Stream.pump,ids]
    | close ids code => rw [Stream.pump,ids,code]; rfl
    | more ids code step => rw [Stream.pump,ids,code]; exact suspend_iff.mpr step

inductive Submit (s : Stream) (id : Nat) : Stream → Ops → Prop
  | wait : s.executing = true → Submit s id (s.enqueue id) [.alloc]
  | start {t ops} : s.executing = false → Pump (s.enqueue id) (id+1) t ops →
      Submit s id t (.alloc :: ops)

theorem submit_iff {s : Stream} {id t ops} : s.submit id = (t,ops) ↔ Submit s id t ops := by
  constructor
  · intro h
    rw [Stream.submit] at h
    cases busy : s.executing with
    | true =>
      rw [busy] at h
      cases h
      exact .wait busy
    | false =>
      obtain ⟨next,out,eq⟩ : ∃ next out, (s.enqueue id).pump (id+1) = (next,out) :=
        ⟨_,_,rfl⟩
      dsimp only at h
      rw [busy,eq] at h
      cases h
      exact .start busy (pump_iff.mp eq)
  · intro h
    cases h with
    | wait busy => rw [Stream.submit,busy]; rfl
    | start busy p => rw [Stream.submit]; dsimp only; rw [busy,pump_iff.mpr p]; rfl

end JsProof.Test262.AsyncGeneratorRequests
