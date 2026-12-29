import ObjectStringPlus
import Test262RegExpSubstitutionRun
import Test262StringPatternReplace

/-! A primitive template or a string-led addition. Concatenation
precedes @@replace. The substitution machinery then scans that
result, rather than scanning each operand in isolation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringPatternTemplate
open Objects
open Values (Text Datum)
open StringScripts (World operations)
open StringPatternReplace (text)

inductive Expr where
  | value (d : Datum)
  | plus (s : Text) (d : Datum)
  deriving Lean.ToExpr

def evaluate (h : World) : Expr → Option (Objects.Value × World)
  | .value d => some (.primitive d,h)
  | .plus s d => do
    let (u,t) ← Strings.Plus.add operations h s (.primitive d)
    return (text u,t)

inductive Evaluated (h : World) : Expr → Objects.Value → World → Prop where
  | value : Evaluated h (.value d) (.primitive d) h
  | plus : Strings.Plus.Adds operations h s (.primitive d) u t →
      Evaluated h (.plus s d) (text u) t

theorem evaluated (ok : evaluate h x = some (v,t)) : Evaluated h x v t := by
  cases x with
  | value => cases ok;exact .value
  | plus =>
    rw [evaluate] at ok
    obtain ⟨⟨_,_⟩,sum,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .plus (Strings.Plus.add_iff.mp sum)

theorem two_captures (left right tail : Text) :
    RegExpReplace.digits [some left,some right] 49 (49::tail) =
      (.fixed left,49::tail) :=
  RegExpReplace.fallback_digit (by rfl)

end JsProof.Test262.StringPatternTemplate
