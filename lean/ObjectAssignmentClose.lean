import ObjectRules

/-!
ECMA-262 2025 §§7.3.10, 7.4.11. Run GetMethod and, where required,
call the obtained return method with the iterator receiver. Preserve
all effects even when the pending throw supersedes a second failure.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Assignment
open Values

namespace Closing

variable {S A : Type}

def returnKey : Key := .string [114,101,116,117,114,110]

structure Hooks (S : Type) where
  call : Calls S
  callable : Heap S → ObjectId → Bool

def invoke (hooks : Hooks S) (it : ObjectId) : Outcome S Value → Outcome S (Option Value)
  | (.throwValue err,h) => (.throwValue err,h)
  | (.typeError,h) => (.typeError,h)
  | (.normal (.primitive .null),h) | (.normal (.primitive .undef),h) => (.normal none,h)
  | (.normal (.object method),h) =>
    if hooks.callable h method then Outcome.map some (hooks.call method (.object it) [] h)
    else (.typeError,h)
  | (.normal _,h) => (.typeError,h)

def finish (prior : Completion A) (result : Outcome S (Option Value)) : Outcome S A :=
  let exit := match prior with
    | .typeError => .typeError
    | .throwValue err => .throwValue err
    | .normal _ => match result.1 with
      | .throwValue err => .throwValue err
      | .typeError => .typeError
      | .normal none | .normal (some (.object _)) => prior
      | .normal (some _) => .typeError
  (exit,result.2)

def close (hooks : Hooks S) (h : Heap S) (it : ObjectId) (prior : Completion A) :
    Option (Outcome S A) := do
  let result ← Objects.get hooks.call h it returnKey (.object it) h.nodes.length
  return finish prior (invoke hooks it result)

def Closed (hooks : Hooks S) (h : Heap S) (it : ObjectId) (prior : Completion A)
    (out : Outcome S A) : Prop :=
  ∃ result, Get hooks.call h it returnKey (.object it) h.nodes.length result ∧
    finish prior (invoke hooks it result) = out

variable {hooks : Hooks S} {h t : Heap S} {it fn : ObjectId} {prior : Completion A}
  {out : Outcome S A}

theorem close_iff : close hooks h it prior = some out ↔ Closed hooks h it prior out := by
  unfold close
  cases read : Objects.get hooks.call h it returnKey (.object it) h.nodes.length with
  | none =>
    constructor
    · intro impossible;cases impossible
    · rintro ⟨_,get,_⟩
      cases read.symm.trans (get_iff.mp get)
  | some result =>
    constructor
    · intro ok;cases ok;exact ⟨result,get_iff.mpr read,rfl⟩
    · rintro ⟨_,get,rfl⟩
      cases Option.some.inj (read.symm.trans (get_iff.mp get))
      rfl

theorem saved (result : Outcome S (Option Value)) (err : Value) :
    finish (A := A) (.throwValue err) result = (.throwValue err,result.2) := rfl

theorem failure (result : Outcome S (Option Value)) :
    finish (A := A) .typeError result = (.typeError,result.2) := rfl

theorem getter_failure {e : Value}
    (read : Get hooks.call h it returnKey (.object it) h.nodes.length (.throwValue e,t))
    (err : Value) :
    close (A := A) hooks h it (.throwValue err) = some (.throwValue err,t) :=
  close_iff.mpr ⟨_,read,rfl⟩

theorem call_preserved
    (read : Get hooks.call h it returnKey (.object it) h.nodes.length (.normal (.object fn),t))
    (yes : hooks.callable t fn = true) (err : Value) :
    close (A := A) hooks h it (.throwValue err) =
      some (.throwValue err,(hooks.call fn (.object it) [] t).2) := by
  apply close_iff.mpr
  refine ⟨_,read,?_⟩
  rw [invoke,ite_eq_left yes]
  rfl

theorem invalid_return (v : A) (d : Datum) (h : Heap S) :
    finish (.normal v) (.normal (some (.primitive d)),h) = (.typeError,h) := rfl

theorem absent (prior : Completion A) (h : Heap S) :
    finish prior (.normal none,h) = (prior,h) := by cases prior <;> rfl

theorem keep_original {got : Outcome S Value}
    (read : Get hooks.call h it returnKey (.object it) h.nodes.length got) (err : Value) :
    close (A := A) hooks h it (.throwValue err) =
      some (.throwValue err,(invoke hooks it got).2) :=
  close_iff.mpr ⟨_,read,rfl⟩

end Closing

end JsProof.Objects.Assignment
