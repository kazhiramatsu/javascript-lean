import Test262RegExpCharacterClassesSyntax
import Test262RegExpScan

/-! Full Script consumption. All lexical bindings must be fresh,
including the two nested loop variables. No property assignment or
external source of regular expressions can enter this fragment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

namespace JsProof.Test262.RegExpCharacterClasses
open Objects EscapedClasses
open Values (Text)
open RegExpFold (Alphabet)
open JsProof.RegExp.Property (Block text)


abbrev lexAll := RegExpScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  let ((name,b),t) ← build (ts.map Lex.Token.kind)
  let ((ids,e,pos),t) ← declarations t
  let regexes::errors::_ := ids | none
  let (rx,t) ← iteration regexes t
  let t ← condition pos rx name t
  let (item,t) ← iteration name t
  guard (unique (item :: rx :: name :: ids))
  let t ← condition pos rx item t
  let t ← appendError errors item t
  let (n,msg) ← expectation errors t
  return ⟨b,e,pos,n,msg⟩

end JsProof.Test262.RegExpCharacterClasses
