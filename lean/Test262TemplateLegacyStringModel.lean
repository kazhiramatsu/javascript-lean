import Test262TemplateLegacyStringRead
import ObjectStringExpression

/-! Legacy escapes are restricted to the quoted literal in the hole.
Its value is already a string. The ordinary ToString operation cannot
consult user code, and its conversion preserves an arbitrary heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemplateLegacyString
open Values (Text)
open GeneratorMeta (unpack repack)
open AnnexProperty (allowed permit)
open Objects (Heap)
open StringLegacy (Digits ReadDigits decode decode_iff Decoded)
open TemplateValues (Segment Section sectionText section_iff)
open Objects.Strings (Ops toText allowed_iff)
open Objects.Strings.Composition (text as_text)

def check (p : Program) : Bool :=
  match p.first.cooked,decode false p.digits,p.last.cooked with
  | some a,some x,some b =>
    decide (p.digits ≠ [0]) &&
      ((Objects.Strings.allowed a && Objects.Strings.allowed x) &&
       (Objects.Strings.allowed b && Objects.Strings.allowed (a ++ x))) &&
      (Objects.Strings.allowed p.expected && decide ((a ++ x) ++ b = p.expected))
  | _,_,_ => false

def Coerced (s : Text) := ∀ {S : Type} (ops : Ops S) (h : Heap S),
  toText ops h (text s) = some (.normal s,h)

structure Verified (p : Program) : Prop where
  strictError : decode true p.digits = none
  evaluated : ∃ a x b, p.first.cooked = some a ∧ p.last.cooked = some b ∧
    Decoded false p.digits x ∧ Coerced x ∧
    Text.Representable a ∧ Text.Representable x ∧ Text.Representable b ∧
    Text.Representable (a ++ x) ∧ Text.Representable p.expected ∧
    (a ++ x) ++ b = p.expected

theorem strict_error {ds : Digits} (ne : ds ≠ [0]) : decode true ds = none := by
  cases h : decode true ds with
  | none => rfl
  | some v => exact False.elim (ne (StringLegacy.strict_iff.mp h).1)

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next a x b first parsed last =>
    obtain ⟨conditions,answer⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ne,lengths⟩ := Bool.and_eq_true_iff.mp conditions
    obtain ⟨ax,bs⟩ := Bool.and_eq_true_iff.mp lengths
    obtain ⟨validA,validX⟩ := Bool.and_eq_true_iff.mp ax
    obtain ⟨validB,validSum⟩ := Bool.and_eq_true_iff.mp bs
    obtain ⟨validExpected,same⟩ := Bool.and_eq_true_iff.mp answer
    exact ⟨strict_error (of_decide_eq_true ne),a,x,b,first,last,decode_iff.mp parsed,
      fun ops h => as_text (allowed_iff.mp validX) ops h,
      allowed_iff.mp validA,allowed_iff.mp validX,allowed_iff.mp validB,
      allowed_iff.mp validSum,allowed_iff.mp validExpected,of_decide_eq_true same⟩
  next => cases ok

end JsProof.Test262.TemplateLegacyString
