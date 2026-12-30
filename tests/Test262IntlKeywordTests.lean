import Test262Reflexivity
import Test262IntlKeyword

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlKeyword.Checks
open Objects Values
open Intl.Options (ascii)

open Intl.Keyword
def row (k : Intl.Keyword.Field) (tag : String) (opt : Supplied)
    (seen : Intl.Keyword.Target) : Bool :=
  Row.verify ⟨k,ascii tag,opt,seen⟩

example : row .collation "zh-u-co-true" .absent (.pair [] []) = true := by kernel_rfl
example : row .numbering "de-u-nu" .absent (.pair [] []) = true := by kernel_rfl
example : row .numbering "de" .absent (.pair [] []) = false := by kernel_rfl
example : row .numbering "en-u-co-abc" .absent (.property (ascii "abc")) = false := by kernel_rfl
example : row .numbering "en-u-nu-ab" .absent (.property (ascii "ab")) = false := by kernel_rfl
example : row .numbering "zh-u-nu-latn" (.literal (ascii "Z900-Y12"))
    (.tag (ascii "zh-u-nu-z900-y12")) = true := by kernel_rfl
example : row .calendar "de-u-ca-iso8601" (.upper (ascii "xyz"))
    (.property (ascii "xyz")) = true := by kernel_rfl
example : row .calendar "de-u-ca-islamicc" .absent
    (.alias (ascii "de-u-ca-islamic-civil") (ascii "islamic-civil")) = true := by kernel_rfl
example : row .calendar "de" (.literal (ascii "ethiopic-amete-alem"))
    (.property (ascii "ethioaa")) = true := by kernel_rfl
example : row .collation "de-u-co-abcd" .absent
    (.pair (ascii "abcd") (ascii "bcd")) = false := by kernel_rfl

example (f : Unit → List Text) : Intl.Keyword.lookup (some []) f = [[]] := (explicitEmpty f).1

def cons (space : String) :=
  (do
    let .ok ts := lexAll ("let loc =new Intl.Locale(locale)" ++ space ++
      "let collations = loc.getCollations();assert.sameValue(loc.collation,") | none
    Read.body .collation ts : Option Tokens).isSome

example : cons " " = false := by kernel_rfl
example : cons "/*\n*/" = true := by kernel_rfl
example : cons ";" = true := by kernel_rfl

#print axioms JsProof.Test262.IntlKeyword.passBoth
end JsProof.Test262.IntlKeyword.Checks
