import Test262AsyncGeneratorBrand
import Test262PromiseSpecTheorems

/-!
A group is nonempty by construction. Each explicit method lookup must
succeed and the supplied value must fail the internal-slot check. Each
result has its own reaction before the aggregate starts listening.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorBrand
open Async (Outcome unitResult)

inductive Calls : Nat → List Call → Ops → Prop
  | nil {i} : Calls i [] []
  | cons {i c cs ops} :
      c.method.dispatch = some (c.method.functionId,10) →
      validate none c.receiver.layout = .typeError →
      Calls (i+1) cs ops →
      Calls i (c :: cs) (.alloc :: .settle (request i) (.rejected (.object i)) ::
        .alloc :: .on (request i) (.inspect i c.expected) :: ops)

theorem calls_iff {i cs ops} : Calls i cs ops ↔ ops = rejectAll i cs := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons _ _ _ ih => cases ih; rfl
  · rintro rfl
    induction cs generalizing i with
    | nil => exact .nil
    | cons c cs ih => exact .cons (dispatched _) (incompatible _) ih

inductive Attach : Nat → List Call → Ops → Prop
  | endGroup {n} :
      Attach n [] [.alloc,.on (group n) .pass,.alloc,.on (passed n) .done]
  | next {i c cs ops} : Attach (i+1) cs ops →
      Attach i (c :: cs) (.alloc :: .on (child i) (.collect i) :: ops)

theorem attach_iff {i cs ops} :
    Attach i cs ops ↔ ops = collect i cs ++
      [.alloc,.on (group (i+cs.length)) .pass,.alloc,.on (passed (i+cs.length)) .done] := by
  constructor
  · intro h
    induction h with
    | endGroup => rfl
    | @next i c cs ops _ ih =>
      rw [List.length_cons, Nat.add_succ, ← Nat.succ_add i cs.length,ih]
      rfl
  · rintro rfl
    induction cs generalizing i with
    | nil => exact .endGroup
    | cons c cs ih =>
      rw [List.length_cons, Nat.add_succ, ← Nat.succ_add i cs.length]
      exact .next ih

inductive Initial (p : Program) : Log → Ops → Prop
  | enter {first tail} : Calls 0 p.calls first → Attach 0 p.calls tail →
      Initial p ⟨{remaining := p.calls.length},[]⟩ (first ++ .alloc :: tail)

theorem initial_iff {p l ops} : Initial p l ops ↔ (p.initial,p.commands) = (l,ops) := by
  constructor
  · intro h
    cases h with
    | enter a b =>
      rw [calls_iff] at a
      rw [attach_iff,Nat.zero_add] at b
      rw [a,b]
      rfl
  · intro h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact .enter (calls_iff.mpr rfl) (attach_iff.mpr (by rw [Nat.zero_add]))

end JsProof.Test262.AsyncGeneratorBrand
