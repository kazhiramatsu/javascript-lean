import Test262StringFunctionSpanSyntax

/-! The entire alternate branch and the trailing declaration must
agree with the method, arguments and binding of the tested expression. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringFunctionSpan

abbrev lexAll := RegExpScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  guard (StringPattern.Parser.restricted ts)
  let ((id,v),t) ← opening (ts.map Lex.Token.kind)
  let (nestedCall,.word "if"::.lp::t) ← borrow id t | none
  let (expr,.word "!=="::.text want::.rp::.lc::.word "throw"::.word "new"::
    .word "Test262Error"::.lp::.text _::.sign false::t) ← invocation id nestedCall t | none
  let (again,[.rp,.semi,.rc,.word "function",.word f,.lp,.rp,.lc,.rc,.semi]) ←
    invocation id nestedCall t | none
  guard (decide (expr = again) && f == id)
  return ⟨id,expr,v,want⟩

end JsProof.Test262.StringFunctionSpan
