import Test262RegExpSweepTerms

/-! Exactly one null observation and one counter loop. The
initializer scopes and the declaration order are checked separately
from the asserted outcomes. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSweep
abbrev lexAll := RegExpScan.lexAll
open TypedArrayBrands (Tokens)
open PrimitiveHome (key)

def before (ts : Tokens) : Option Program := do
  let ((m,p),rest) ← Parser.negative ts
  let ((names,q),[]) ← Parser.counting rest | none
  return ⟨m,names,false,p,q⟩

def after (ts : Tokens) : Option Program := do
  let ((names,q),rest) ← Parser.counting ts
  let ((m,p),[]) ← Parser.negative rest | none
  return ⟨m,names,true,p,q⟩

def parse (ts : Lex.Tokens) : Option Program := do
  let kinds := ts.map (·.kind)
  let p ← before kinds <|> after kinds
  guard (fresh (key p.missName) p.names p.later)
  return p

end JsProof.Test262.RegExpSweep
