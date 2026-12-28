import ObjectRegExpEscapeRules
import ObjectStringConversion

/-! ECMA-262 (2025) §22.2.5.1. The String check precedes any
conversion. The receiver is ignored and the only possible abrupt
completion in this model is TypeError on a non-string argument.
An input or result outside the String size limit has no execution. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpEscape
open Values (Text)
open Strings.Iteration (split)
open RegExpUnicode (points)

def invoke (h : Heap σ) (_receiver : Value) : Value → Option (Completion Text × Heap σ)
  | .primitive (.text s) =>
    let out := escape s
    if Strings.allowed s && decide (out.length ≤ 9007199254740991)
    then some (.normal out,h) else none
  | _ => some (.typeError,h)

def Returned (s out : Text) :=
  Text.Representable s ∧ Writes [] (points (split s)) out ∧
    Text.Representable out ∧ Strings.Unicode.wellFormed out = true

variable {h t : Heap σ} {r v : Value} {s out : Text}

theorem invoke_iff :
    invoke h r (.primitive (.text s)) = some (.normal out,t) ↔ Returned s out ∧ t = h := by
  rw [invoke]
  dsimp only
  constructor
  · split
    next yes =>
      intro eq;cases eq
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
      have valid := Strings.allowed_iff.mp a
      have good := well_formed valid.1
      exact ⟨⟨valid,escape_iff.mp rfl,⟨good.1,of_decide_eq_true b⟩,good.2⟩,rfl⟩
    next => intro h;cases h
  · rintro ⟨⟨input,writes,fit,_⟩,rfl⟩
    rw [escape_iff.mpr writes,Strings.allowed_iff.mpr input,decide_eq_true fit.2];rfl

theorem rejected_iff :
    invoke h r v = some (.typeError,t) ↔ (∀ s, v ≠ .primitive (.text s)) ∧ t = h := by
  cases v with
  | primitive d =>
    cases d
    case text s =>
      constructor
      · rw [invoke];dsimp only;split <;> intro h <;> cases h
      · exact fun h => False.elim (h.1 s rfl)
    all_goals
      constructor
      · intro eq;cases eq;exact ⟨(fun _ h => nomatch h),rfl⟩
      · rintro ⟨_,rfl⟩;rfl
  | _ =>
    constructor
    · intro eq;cases eq;exact ⟨(fun _ h => nomatch h),rfl⟩
    · rintro ⟨_,rfl⟩;rfl

theorem objects_rejected (h : Heap σ) (receiver : Value) (i : ObjectId) :
    invoke h receiver (.object i) = some (.typeError,h) := rfl

end JsProof.Objects.RegExpEscape
