import Test262AsyncOptionalAwait
import Test262PromiseSpecTheorems
import Test262AsyncEdgeComplete

/-!
For-await requests have distinct fulfilled iterator-result tokens.
A data reply advances the cursor and issues another pull. Completion
checks the accumulated sum without reading a missing value property.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.OptionalAwait
open Async (Outcome unitResult)

open GeneratorMeta (num)
abbrev Ops := List (AsyncEdge.Op Tag)

inductive Request (p : Program) (id : Nat) (s : Data) : Data → Ops → Prop
  | issue {r h} : pull p.limit s.cursor s.heap = some (r,h) →
      Request p id s {s with heap := h}
        [.alloc,.settle id (.fulfilled (.object (5+s.cursor))),.on id (.resume r)]

theorem request_iff {p id s t ops} : request p id s = some (t,ops) ↔ Request p id s t ops := by
  constructor
  · intro h
    obtain ⟨⟨_,_⟩,step,h⟩ := AsyncEdge.bind_some h
    cases h
    exact .issue step
  · rintro ⟨step⟩
    rw [request,step]
    rfl

inductive Initial (p : Program) : Data → Ops → Prop
  | enterLoop {s ops} : Request p 1 {heap := space 0} s ops →
      Initial p s (.alloc :: (ops ++ [.alloc,.on 0 .report]))

theorem initial_iff {p s ops} : beginLoop p = some (s,ops) ↔ Initial p s ops := by
  constructor
  · intro h
    rw [beginLoop,entered] at h
    obtain ⟨_,eq,h⟩ := AsyncEdge.bind_some h
    cases eq
    obtain ⟨⟨_,_⟩,step,h⟩ := AsyncEdge.bind_some h
    cases h
    exact .enterLoop (request_iff.mp step)
  · rintro ⟨step⟩
    rw [beginLoop,entered]
    dsimp only [bind,Option.bind]
    rw [request_iff.mpr step]
    rfl

def withCheck (p : Program) (s : Data) :=
  {s with compared := s.compared ++ [(p.expected,s.count)]}

inductive Resume (p : Program) (id : Nat) (s : Data) (r : Reply) : Data → Ops → Prop
  | more {t ops} : inspect r = some (some (num s.cursor)) →
      Request p id {s with cursor := s.cursor+1,count := s.count+s.cursor} t ops →
      Resume p id s r t ops
  | success : inspect r = some none → p.expected = s.count →
      Resume p id s r (withCheck p s) [.settle 0 unitResult]
  | failure : inspect r = some none → p.expected ≠ s.count →
      Resume p id s r (withCheck p s) [.settle 0 (.rejected (.testError 0))]

theorem resume_iff {p id s r t ops} : resume p id s r = some (t,ops) ↔ Resume p id s r t ops := by
  constructor
  · intro h
    obtain ⟨value,read,h⟩ := AsyncEdge.bind_some h
    cases value with
    | some v =>
      obtain ⟨_,ok,h⟩ := AsyncEdge.bind_some h
      rw [AsyncEdge.guard_true ok] at read
      exact .more read (request_iff.mp h)
    | none =>
      cases h
      by_cases eq : p.expected = s.count
      · rw [asserted,ite_eq_left eq]
        exact .success read eq
      · rw [asserted,ite_eq_right eq]
        exact .failure read eq
  · intro h
    cases h with
    | more read step =>
      rw [resume,read]
      dsimp only [bind,Option.bind]
      rw [AsyncEdge.allowed rfl]
      exact request_iff.mpr step
    | success read eq => rw [resume,read,asserted,ite_eq_left eq]; rfl
    | failure read eq => rw [resume,read,asserted,ite_eq_right eq]; rfl

end JsProof.Test262.OptionalAwait
