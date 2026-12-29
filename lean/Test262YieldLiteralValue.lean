import Test262GeneratorMetaRealm
import Test262NumberTextWitness
import Test262RegExpContextRun

/-!
ECMA-262 (2025) §13.2.8. A template keeps the literal spans and
substitutes the value passed to the *second* next. Each decimal
spelling is checked against the nearest/even renderer. In the second
form the literal is allocated when execution reaches the operand,
and a subsequent test observes that very object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldLiteral
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open StringScripts (World)
open JsProof.Test262.RegExpContext (invoke project Invoked invoked)

structure Template where
  head : Text
  middle : Text
  value : Nat
  tail : Text
  deriving Repr, Lean.ToExpr

def Template.expand (t : Template) (a b : Text) :=
  t.head ++ a ++ t.middle ++ b ++ t.tail

def Template.interpolate (t : Template) (n : Nat) (v : V) : Option V := do
  guard (decide (v = num n))
  let a := NumberText.digits n
  let b := NumberText.digits t.value
  guard (NumberText.Witness.accepts (Number.ofNat n) a)
  guard (NumberText.Witness.accepts (Number.ofNat t.value) b)
  let s := t.expand a b
  guard (decide (s.length < 2^53))
  return .primitive (.text s)

theorem Template.interpolated {t : Template} {n v out} (ok : t.interpolate n v = some out) :
    v = num n ∧ ∃ a b, NumberText.render (Number.ofNat n) = some a ∧
      NumberText.render (Number.ofNat t.value) = some b ∧ (t.expand a b).length < 2^53 ∧
      out = .primitive (.text (t.expand a b)) := by
  obtain ⟨_,eq,ok⟩ := unpack ok
  obtain ⟨_,h1,ok⟩ := unpack ok
  obtain ⟨_,h2,ok⟩ := unpack ok
  obtain ⟨_,short,ok⟩ := unpack ok
  cases ok
  exact ⟨of_decide_eq_true (guarded eq),_,_,NumberText.Witness.rendered (guarded h1),
    NumberText.Witness.rendered (guarded h2),of_decide_eq_true (guarded short),rfl⟩

inductive Form where
  | regexp (pattern : Test262.RegExpContext.Literal) (subject : Text)
  | template (t : Template) (argument : Nat)
  deriving Repr, Lean.ToExpr

structure Plan where
  form : Form
  initial : Bool
  final : Bool
  deriving Repr, Lean.ToExpr

inductive Expected where
  | literal (d : Datum)
  | sent
  deriving Repr, Lean.ToExpr

def Expected.value (x : V) : Expected → V
  | .literal d => .primitive d
  | .sent => x

structure Program where
  plan : Plan
  expected : List Expected
  deriving Repr, Lean.ToExpr
end JsProof.Test262.YieldLiteral
