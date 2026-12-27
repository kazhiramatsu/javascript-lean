import Test262StringHookObserve

/-! The whole Script is one setup and one complete observation block.
Only ordinary parameterless function expressions can provide the
captured this and arguments values. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringHook
abbrev lexAll := DataViewNumericScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  let (pattern,rest) ← Parser.empty (StringScripts.Parser.kinds false ts)
  if let some (n,xs) := Parser.names pattern rest then
    let (selector,tail) ← Parser.capture n xs
    return ← Parser.recorded n selector tail
  let ((selector,b),xs) ← Parser.poison pattern rest
  Parser.abrupt pattern selector b xs

end JsProof.Test262.StringHook
