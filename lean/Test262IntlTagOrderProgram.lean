import Test262IntlUnicodeKeysRead

/-!
The grammar preserves object entry order, the optional canonical default
and the input distinction between the two constructors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTagOrder
open Values Objects


open Intl.Options (ascii)
abbrev Rows := List (Text × Text)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlUnicodeKeys.lexAll

inductive Program where
  | either (raw other : Text)
  | array (fallback : Bool) (rows : Rows)
  | entries (repeated : Bool) (rows : Rows) (bad : List Text)
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read
open PromiseMethod (take)
abbrev Words := List Runtime.Lexeme
abbrev template := IntlKeyword.Read.template
abbrev same := IntlKeyword.Read.same
abbrev construct := IntlKeyword.Read.construct

def localeCall (v : String) : Words :=
  [.word "Intl",.dot,.word "getCanonicalLocales",.lp,.word v,.rp]

def either (ts : Tokens) : Option Program := do
  let ⟨.str raw,_⟩::t ← take [.word "var",.word "locale",.eq] ts | none
  let ⟨.str other,_⟩::t ← take [.semi,.word "var",.word "sorted",.eq] t | none
  let t ← take ([.semi,.word "var",.word "canonicalLocales",.eq] ++ localeCall "locale" ++
    [.semi] ++ same ++ [.word "canonicalLocales",.dot,.word "length",.comma,.number 1,.rp,.semi]) t
  let [] ← take [.word "var",.word "canonicalLocale",.eq,.word "canonicalLocales",.lb,.number 0,.rb,
    .semi,.word "assert",.lp,.lp,.word "canonicalLocale",.same,.word "locale",.rp,
    .word "#or",.lp,.word "canonicalLocale",.same,.word "sorted",.rp,.rp,.semi] t | none
  return .either raw other

def pair (fallback : Bool) (ts : Tokens) : Option ((Text × Text) × Tokens) := do
  let ⟨.str raw,_⟩::t ← take [.lc,.word "tag",.colon] ts | none
  let t ← take [.comma] t
  if let ⟨.rc,_⟩::rest := t then
    guard fallback
    return ((raw,raw),rest)
  let ⟨.str expected,_⟩::t ← take [.word "canonical",.colon] t | none
  return ((raw,expected),← take [.comma,.rc] t)

def list (fallback : Bool) : Nat → Tokens → Option (Rows × Tokens)
  | 0,ts => do return ([],← take [.rb,.semi] ts)
  | n+1,ts => do
    let (values,t) ← pair fallback ts
    let (tail,t) ← list fallback n (← take [.comma] t)
    return (values::tail,t)

def array (fallback : Bool) (ts : Tokens) : Option Program := do
  let decl := if fallback then "var" else "const"
  let label := if fallback then "testData" else "regularGrandfathered"
  let t ← take [.word decl,.word label,.eq,.lb] ts
  let (rows,t) ← list fallback (if fallback then 13 else 4) t
  let assignment : Words := if fallback then [.eq,.word "tag"] else []
  let t ← take ([.word "for",.lp,.word "const",.lc,.word "tag",.comma,.word "canonical"] ++
    assignment ++ [.rc,.word "of",.word label,.rp,.lc]) t
  let message := "The value of Intl.getCanonicalLocales(tag)[0] equals the value of `canonical`"
  let ending : Words := if fallback then [.comma,.str (ascii message)] else []
  let [] ← take (same ++ localeCall "tag" ++ [.lb,.number 0,.rb,.comma,.word "canonical"] ++
    ending ++ [.rp,.semi,.rc]) t | none
  return .array fallback rows

end Read
end JsProof.Test262.IntlTagOrder
