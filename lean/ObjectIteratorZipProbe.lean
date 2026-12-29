import ObjectIteratorZipClose

/-!
Strict mode, after the first iterator finishes. Probe subsequent records
with IteratorStep, omitting the value access. Remove an exhausted or
throwing record, retain a live record when the lengths disagree.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

variable {A : Type}

def probe (ops : Hooks S) : List Record → Heap S → Option (Outcome S (Option A))
  | [],h => some (.normal none,h)
  | r::rs,h => do
    let (m,t) ← step ops false r h
    match m with
    | .failed _ e => closeAll ops rs t (abrupt e)
    | .exhausted => probe ops rs t
    | .item _ => closeAll ops (r::rs) t .typeError

inductive Probed (ops : Hooks S) : List Record → Heap S → Outcome S (Option A) → Prop where
  | nil : Probed ops [] h (.normal none,h)
  | failed (move : Moved ops false r h (.failed loc e,t))
      (drain : Unwound ops t (abrupt e) rs out) : Probed ops (r::rs) h out
  | exhausted (move : Moved ops false r h (.exhausted,t))
      (rest : Probed ops rs t out) : Probed ops (r::rs) h out
  | overflow (move : Moved ops false r h (.item obj,t))
      (drain : Unwound ops t .typeError (r::rs) out) : Probed ops (r::rs) h out

variable {ops : Hooks S} {rs : List Record} {h : Heap S} {out : Outcome S (Option A)}

theorem Probed.run (p : Probed ops rs h out) : probe ops rs h = some out := by
  induction p with
  | nil => rfl
  | failed m d => rw [probe,m.run]; exact d.run
  | exhausted m _ ih => rw [probe,m.run]; exact ih
  | overflow m d => rw [probe,m.run]; exact d.run

theorem probe_iff : probe ops rs h = some out ↔ Probed ops rs h out := by
  refine ⟨?_,Probed.run⟩
  induction rs generalizing h with
  | nil => intro eq; cases eq; exact .nil
  | cons r rs ih =>
    rw [probe]
    cases next : step ops false r h with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨m,t⟩ := pair
      cases m with
      | failed _ _ => exact fun ok => .failed (step_iff.mp next) (closeAll_iff.mp ok)
      | exhausted => exact fun ok => .exhausted (step_iff.mp next) (ih ok)
      | item _ => exact fun ok => .overflow (step_iff.mp next) (closeAll_iff.mp ok)

inductive AllDone (ops : Hooks S) : List Record → Heap S → Heap S → Prop where
  | nil : AllDone ops [] h₀ h₀
  | cons (head : Moved ops false r h₀ (.exhausted,t))
      (others : AllDone ops tail t s) : AllDone ops (r::tail) h₀ s

theorem Probed.complete (p : Probed ops rs h out) {data : Option A}
    (ok : out.1 = .normal data) : data = none ∧ AllDone ops rs h out.2 := by
  induction p with
  | nil => cases ok; exact ⟨rfl,.nil⟩
  | failed _ d =>
    have impossible := ok.symm.trans d.saved
    exact False.elim ((fun {x : Reason} (bad : (.normal data : Completion (Option A)) = abrupt x) =>
      by cases x <;> cases bad) impossible)
  | exhausted m _ ih =>
    obtain ⟨eq,t⟩ := ih ok
    exact ⟨eq,.cons m t⟩
  | overflow _ d =>
    have fail := Unwound.saved (err := .typeError) d
    cases ok.symm.trans fail

end JsProof.Objects.Iteration.Zip
