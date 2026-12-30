import Test262IntlDigitCoercionNumeric

/-!
The post-conversion result is determined by digit resolution or by the string option domain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDigitCoercion
open Values Objects


open Intl
open Intl.Digits.Operand
open Intl.Options (ascii field)
open IntlLocaleRange (codec)

def events (m : Mode) (x : Source) : List Event :=
  [.getter m.first,.getter m.last] ++
    match x with
    | .byNumber => [.primitive,.primitive]
    | .byText => [.primitive,.inherited,.primitive]
    | _ => []

def Outcome (m : Mode) (x : Source) (v : Objects.Value) : Prop :=
  ∃ parts, Digits.Evaluated (x.code m) .decimal (.ok parts) ∧
    match m with
    | .increment => v = ArrayCallback.indexValue parts.step
    | .trailing => (x.input = .undef ∧ v = label false) ∨
      ∃ s, Strings.Coerced (ops codec sym m x) (gotten m x) x.input .string codec.asText
        (.normal s,after m x) ∧ Intl.Locales.text s = v ∧
        (s = ascii "auto" ∨ s = ascii "stripIfInteger")

theorem determined {m x} (ok : accepts m x = true) : Outcome m x (x.result m) := by
  obtain ⟨parts,eval,eq⟩ := computed ok
  refine ⟨_,eval,?_⟩
  cases m with
  | increment => exact congrArg ArrayCallback.indexValue eq.symm
  | trailing =>
    rcases converted _ _ ok with ⟨missing,_⟩ | valid
    · exact Or.inl ⟨missing,by cases x <;> first | rfl | cases missing⟩
    obtain ⟨s,read,out⟩ := valid
    refine Or.inr ⟨s,read,out,?_⟩
    cases x <;> first | cases ok; done | injection out with eq; injection eq with eq; cases eq; first | exact .inl rfl | exact .inr rfl

end JsProof.Test262.IntlDigitCoercion
