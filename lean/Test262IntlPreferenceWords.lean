import Test262IntlPreferenceLex

/-!
Parse the string-valued choices and verify each call, argument, comparison
and diagnostic template in its original order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPreference
open Values Objects


open Intl.Options (ascii)
open Intl.Preference (Tag)
open PromiseMethod (take)

namespace Read

def label (f : Form) (t : Tag) (getter : Bool) : String :=
  let arg := f.name ++ ": \"${" ++ f.name ++ "}\""
  let object := match f with
    | .cycle => "{" ++ arg ++ "}"
    | .casing => if getter then "{ caseFirst }" else "{ " ++ arg ++ " }"
  let member := if getter then f.name ++ " equals \"${expected}\""
    else "toString() returns \"${expect}\""
  "new Intl.Locale(\"" ++ t.input ++ "\", " ++ object ++ ")." ++ member

def choice (f : Form) (t : Tag) (getter := false) :=
  comparison t f.name getter (label f t getter)

def assignment (f : Form) : Words :=
  [.word "expect",.eq,.str (ascii f.tag),.plus,.word "expected",.semi]

def choices (f : Form) (ts : Tokens) : Option Program := do
  let (values,t) ← items word 5 (← take (header (table f)) ts)
  let t ← take [.semi,.word "for",.lp,.word "const",.word f.name,.word "of",.word (table f),.rp,.lc,
    .word "const",.word "expected",.eq,.word "String",.lp,.word f.name,.rp,.semi,.word "let"] t
  let t ← take (assignment f ++ choice f .english) t
  let last := match f with
    | .cycle => choice f .badCycle ++ choice f .oldCycle ++ choice f .badCycle true
    | .casing => assignment f ++ choice f .lower ++ choice f .lower true
  let [] ← take (last ++ [.rc]) t | none
  return .choices f values

end Read
end JsProof.Test262.IntlPreference
