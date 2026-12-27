import Test262StringSubstrRows

/-! Admit the complete triple loop only after matching both helpers,
all numeric array expressions and each lexical scope. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringSubstrReference
open TypedArrayBrands (Reader Tokens)

namespace Parser

def loop (used : List String) : Reader String
  | .word "for" :: .lp :: .word "let" :: .word x :: .word "of" :: ts => do
    guard (fresh used x)
    return (x,ts)
  | _ => none

def compare (used : List String) (fn s a b : String) (ts : Tokens) : Option Message := do
  let (actual,ts) ← binding used ts
  let ts ← eat [.word s,.dot,.word "substr",.lp,.word a,.comma,.word b,.rp,.semi] ts
  let (expected,ts) ← binding (actual :: used) ts
  let ts ← eat [.word fn,.lp,.word s,.comma,.word a,.comma,.word b,.rp,.semi] ts
  let [.text body,.rp,.semi,.rc,.rc,.rc] ← eat (assertion ++
    [.word actual,.comma,.word expected,.comma,.word "`"]) ts | none
  message s a b body

def run (ts : Tokens) : Option Program := do
  let (int,ts) ← integerHelper ts
  let (fn,ts) ← reference int ts
  let (seeds,numbers :: rest,ts) ← sequence [fn,int] ts | none
  let names := numbers :: rest
  let (s,.lb :: ts) ← loop names ts | none
  let (strings,.rp :: .lc :: ts) ← list string ts | none
  let (a,ts) ← loop (s :: names) ts
  let ts ← eat [.word numbers,.rp,.lc] ts
  let (b,ts) ← loop (a :: s :: names) ts
  let ts ← eat [.lb,.word "...",.word numbers,.comma,.word "undefined",.rb,.rp,.lc] ts
  let msg ← compare (b :: a :: s :: names) fn s a b ts
  return ⟨seeds,strings,msg⟩

end Parser

abbrev lexAll := StringSubstrScan.lexAll
def parse (ts : Lex.Tokens) : Option Program := Parser.run (ts.map Lex.Token.kind)

end JsProof.Test262.StringSubstrReference
