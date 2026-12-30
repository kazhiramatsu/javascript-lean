import Test262IntlLanguageIdLex

/-!
Direct calls supply either a string language or explicit undefined.
All expected results come from the parsed string literals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLanguageId
open Values Objects


open Intl.Options (ascii)
open PromiseMethod (take)
namespace Read

def twice (ts : Tokens) : Option Program := do
  let ⟨.str tag,_⟩::t ← take (same ++ construct) ts | none
  let ⟨.str language,_⟩::t ← take [.comma,.lc,.word "language",.colon] t | none
  let [⟨.str expected,_⟩,⟨.rp,_⟩,⟨.semi,_⟩] ← take (.rc::suffix) t | none
  return .twice tag language expected

def absent (name tag : String) (ts : Tokens) : Option (Text × Tokens) := do
  let source := same ++ construct ++ [.str (ascii tag),.comma,.lc,.word name,
    .colon,.word "undefined",.rc] ++ suffix
  let ⟨.str expected,_⟩::t ← take source ts | none
  let label := "new Intl.Locale('" ++ tag ++ "', {" ++ name ++
    ": undefined}).toString() returns \"" ++ tag ++ "\""
  return (expected,← take [.comma,template label,.rp,.semi] t)

def languageUnset (ts : Tokens) : Option Program := do
  let (x,t) ← absent "language" "en" ts
  let (y,t) ← absent "language" "en-US" t
  let [] ← take (thrown "en-els" true) t | none
  return .absentLanguage x y

def scriptUnset (ts : Tokens) : Option Program := do
  let (x,t) ← absent "script" "en" ts
  let (y,t) ← absent "script" "en-DK" t
  let (z,[]) ← absent "script" "en-Cyrl" t | none
  return .absentScript x y z

def report (name tag : String) : Words :=
  let bag : Words := if name = "region" then [.word "options"] else [.lc,.word name,.rc]
  let quoted := if name = "script" then "\"" ++ tag ++ "\"" else "'" ++ tag ++ "'"
  let label := "new Intl.Locale(" ++ quoted ++ ", {" ++ name ++ ": \"${" ++ name ++
    "}\"}).toString() returns \"${expect}\""
  same ++ construct ++ [.str (ascii tag),.comma] ++ bag ++ suffix ++
    [.word "expect",.comma,template label,.rp,.semi]

def assign : Words := [.word "expect",.eq]
def orDefault (base : String) : Words := [.word "expected",.word "#or",.str (ascii base)]

end Read
end JsProof.Test262.IntlLanguageId
