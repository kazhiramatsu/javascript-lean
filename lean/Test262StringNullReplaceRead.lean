import Test262StringNullReplaceRun

/-! Parse direct observations with either the named replacement
function or an independent string literal. Require both variable
names to be local, available and distinct. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringNullReplace
abbrev lexAll := DataViewNumericScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open Values (Text)
open BigIntMethod.Parser (close)

def argument (name : String) : Reader (Option Text)
  | .text t :: xs => some (some t,xs)
  | .word id :: xs => if id = name then some (none,xs) else none
  | _ => none

def action (pattern fn : String) : Reader Action
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .text subject ::
      .dot :: .word method :: .lp :: .word obj :: .comma :: xs => do
    guard (obj = pattern)
    let (t,.rp :: .comma :: .text want :: rest) ← argument fn xs | none
    return (⟨← StringReplace.method method,subject,t,want⟩,← close none rest)
  | _ => none

def read (pattern fn : String) : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | n+1,xs => do
    let (a,rest) ← action pattern fn xs
    return a :: (← read pattern fn n rest)
  | 0,_ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let ((name,q),.word "var" :: .word fn :: .gt :: xs) ←
    StringNullHook.Parser.head .replace (StringScripts.Parser.kinds false ts) | none
  guard (StringHook.Parser.fresh [name,fn])
  let (r,tail) ← StringNullHook.Parser.constant xs
  let actions ← Parser.read name fn ts.length tail
  guard (!actions.isEmpty)
  return ⟨q,r,actions⟩

end JsProof.Test262.StringNullReplace
