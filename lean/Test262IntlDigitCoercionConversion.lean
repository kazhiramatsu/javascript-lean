import ObjectIntlDigitsConverted
import Test262IntlLocaleRangeNumbers
import Test262SymbolIdentity

/-!
The supported rows select primitive numeric inputs, two permitted
strings and pure conversion methods. Verify both the NumberFormat
internal conversion and the later default-hint conversion of the
same column used by the assertion message.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDigitCoercion
open Values Objects


open Objects.Intl.Digits.Operand
open IntlLocaleRange (codec)
open Intl.Options (ascii)
open Intl.Locales (text)
open ArrayCallback (indexValue)

def sym := Symbols.Constant.toPrimitive.id

def accepts (m : Mode) : Source → Bool
  | .missing => true
  | .amount n => decide (m = .increment) && Intl.Digits.increments.any (fun k => decide (n = k))
  | .yes | .two | .byNumber => decide (m = .increment)
  | .auto | .strip | .byText => decide (m = .trailing)

theorem converted (m : Mode) (x : Source) (ok : accepts m x = true) :
    Converted codec sym m x := by
  cases m <;> cases x
  all_goals first | cases ok; done | skip
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (Strings.coerce_iff.mp rfl)
  · exact .inr (Strings.coerce_iff.mp rfl)
  · exact .inr (Strings.coerce_iff.mp (by kernel_rfl))
  · exact .inr (Strings.coerce_iff.mp rfl)
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨ascii "auto",Strings.coerce_iff.mp rfl,rfl⟩
  · exact .inr ⟨ascii "stripIfInteger",Strings.coerce_iff.mp rfl,rfl⟩
  · exact .inr ⟨ascii "stripIfInteger",Strings.coerce_iff.mp rfl,rfl⟩

theorem ordered {m x} (ok : accepts m x = true) :
    Segment codec sym m x (Intl.Options.names .number) (start m x) (after m x) :=
  complete (translated (converted _ _ ok))

end JsProof.Test262.IntlDigitCoercion
