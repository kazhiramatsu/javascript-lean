import Test262IntlSegmentOffsetArgs
import Test262IntlSegmentIndexCheck
import Test262NumberText

/-!
The source forms retain the spelling of every literal. Decimal literals in this finite set have valid unsigned syntax and at most three significant digits. The sign is a unary operation, including for zero. String arguments instead take the numeric-string conversion path at use.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentOffset
open Values Objects


open GeneratorMeta (V str num flag ascii)

def Arg.value : Arg → Option V
  | .integer n => some (num n)
  | .negativeZero => some (.primitive (.number (Number.ofNat 0).negate))
  | .nan => some (.primitive (.number .nan))
  | .literal negative lexeme => do
    let n ← NumericText.toNumber (ascii lexeme)
    return .primitive (.number (if negative then n.negate else n))
  | .boolean b => some (flag b)
  | .string s => some (.primitive (.text s))
  | .null => some (.primitive .null)
  | .missing => some .undef
  | .stringer => some (.object 18)
  | .numberer => some (.object 19)
  | .custom => some (.object 20)

def evaluate : List Arg → Option (List V)
  | [] => some []
  | a::args => do return (← a.value)::(← evaluate args)

inductive Evaluated : List Arg → List V → Prop
  | done : Evaluated [] []
  | visit {a v args vs} : a.value = some v → Evaluated args vs → Evaluated (a::args) (v::vs)

theorem evaluated {args vs} (h : evaluate args = some vs) : Evaluated args vs := by
  induction args generalizing vs with
  | nil => cases h;exact .done
  | cons a args ih =>
    rw [evaluate] at h
    cases v : a.value with
    | none => rw [v] at h;cases h
    | some x =>
      rw [v] at h
      cases w : evaluate args with
      | none => rw [w] at h;cases h
      | some xs => rw [w] at h; cases h; exact .visit v (ih w)

theorem count {args vs} (h : Evaluated args vs) : vs.length = args.length := by
  induction h with
  | done => rfl
  | visit _ _ ih => exact congrArg Nat.succ ih

theorem lengths : (samples false).length = 27 ∧ (samples true).length = 11 := ⟨rfl,rfl⟩

end JsProof.Test262.IntlSegmentOffset
