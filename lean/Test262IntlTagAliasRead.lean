import Test262IntlTagAliasProgram

/-!
Require full consumption, including the second for-of and both result
assertions. The failure arm accepts exactly one non-line-terminated arrow.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTagAlias
open Values Objects


namespace Read
open PromiseMethod (take)

def list (label : String) (n : Nat) (ts : Tokens) : Option (List Text × Tokens) := do
  let t ← take [.word "const",.word label,.eq,.lb] ts
  let (ss,t) ← IntlKeyword.Read.strings (n+1) t
  return (ss,← take [.semi] t)

def loop (v name : String) : Words :=
  [.word "for",.lp,.word "let",.word v,.word "of",.word name,.rp,.lc]

def yesTag : Words :=
  [.word "let",.word "tag",.eq,template "und-u-${key}-yes",.semi]

def yes (ts : Tokens) : Option Program := do
  let (as,t) ← list "unicodeKeys" 5 ts
  let t ← take (loop "key" "unicodeKeys" ++ yesTag ++ [.word "let",.word "canonical",
    .eq,template "und-u-${key}",.semi] ++ aliases) t
  let (others,t) ← list "otherUnicodeKeys" 5 t
  let [] ← take (loop "key" "otherUnicodeKeys" ++ yesTag ++ valid "tag" ++
    result "tag" "tag" ++ [.rc]) t | none
  return .yes as others

def fails (v : String) (t : Tokens) : Option Tokens := do
  let ⟨.arrow,false⟩::t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",
    .comma,.lp,.rp] t | none
  take (call v) t

def digits (ts : Tokens) : Option Program := do
  let (bad,t) ← list "invalidCases" 2 ts
  let (good,t) ← list "validCases" 1 t
  let t ← take (loop "invalid" "invalidCases" ++ wrong "invalid" true) t
  let t ← fails "invalid" t
  let [] ← take ([.rp,.semi,.rc] ++ loop "valid" "validCases" ++ valid "valid" ++
    result "valid" "valid" ++ [.rc]) t | none
  return .digits bad good

end Read

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "const",_⟩::⟨.word "testData",_⟩::_ => Read.table ts
  | ⟨.word "const",_⟩::⟨.word "unicodeKeys",_⟩::_ => Read.yes ts
  | ⟨.word "const",_⟩::⟨.word "invalidCases",_⟩::_ => Read.digits ts
  | _ => none
end JsProof.Test262.IntlTagAlias
