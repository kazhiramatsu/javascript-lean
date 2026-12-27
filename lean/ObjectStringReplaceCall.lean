import ObjectStringReplace
import ObjectStringConversion

/-! The callable branch of String.prototype.replace and replaceAll.
The three explicit arguments refer to the original subject and its
original search string. The offset is measured in UTF-16 code units.
ToString observes the heap returned by the call. A thrown call has
no following ToString. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Functional
open Values (Text Number)
open Replacement (Mode Matches)

structure Job where
  fn : Value
  subject : Text
  search : Text
  deriving Repr, Lean.ToExpr

def Job.args (j : Job) (i : Nat) : List Value :=
  [.primitive (.text j.search),.primitive (.number (.ofNat i)),.primitive (.text j.subject)]

variable {S : Type} {ops : Ops S} {j : Job} {i : Nat} {h : Heap S}

def applyAt (ops : Ops S) (j : Job) (h : Heap S) (i : Nat) :
    Option (Outcome S Text) := do
  let call ← ops.conversion.call h j.fn .undef (j.args i)
  call.bind fun v t => toText ops t v

inductive Applied (ops : Ops S) (j : Job) (h : Heap S) (i : Nat) : Outcome S Text → Prop
  | thrown : ops.conversion.call h j.fn .undef (j.args i) = some (.throwValue e,t) →
      Applied ops j h i (.throwValue e,t)
  | invalid : ops.conversion.call h j.fn .undef (j.args i) = some (.typeError,t) →
      Applied ops j h i (.typeError,t)
  | returned : ops.conversion.call h j.fn .undef (j.args i) = some (.normal v,t) →
      Coerced ops t v .string ops.codec.asText out → Applied ops j h i out

theorem apply_iff : applyAt ops j h i = some out ↔ Applied ops j h i out := by
  constructor
  · intro ok
    obtain ⟨⟨result,t⟩,called,tail⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal v => exact .returned called (coerce_iff.mp tail)
    | typeError => cases tail; exact .invalid called
    | throwValue => cases tail; exact .thrown called
  · intro proof
    cases proof with
    | thrown call | invalid call => rw [applyAt,call];rfl
    | returned call result =>
      rw [applyAt,call]
      exact coerce_iff.mpr result

theorem normal (ok : Applied ops j h i (.normal v,u)) :
    ∃ x t, ops.conversion.call h j.fn .undef (j.args i) = some (.normal x,t) ∧
      Coerced ops t x .string ops.codec.asText (.normal v,u) := by
  cases ok with
  | returned call converted => exact ⟨_,_,call,converted⟩

theorem offset (small : Text.Representable j.subject)
    (sites : Matches j.subject j.search m n is) (hit : i ∈ is) : i ≤ 2^53 :=
  Nat.le_trans (Occurrence.bounded (sites.member hit).2) (Nat.le_trans small.2 (by decide))

theorem exact_position (small : Text.Representable j.subject)
    (sites : Matches j.subject j.search m n is) (a : i ∈ is) (b : k ∈ is)
    (same : Number.ofNat i = Number.ofNat k) : i = k :=
  Number.natural_injective (offset small sites a) (offset small sites b) same

end JsProof.Objects.Strings.Functional
