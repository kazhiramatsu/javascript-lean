import Test262RegExpNewMatcherBinding

/-! A missing GetMethod can arise through either a nullish own
shadow or deletion of the inherited method. Keep the two results
separate, including the exact exception class. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpNewMatcher
abbrev lexAll := RegExpGuardScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open Values (Text)

def observe (n : Names) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word s :: .dot ::
      .word "matchAll" :: .lp :: .word rx :: .rp :: .comma :: .word obj :: .rp :: .semi ::
      .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word a :: .comma ::
      .word t :: .rp :: .semi :: ts => do
    guard (s = n.receiver ∧ rx = n.regexp ∧ obj = n.result ∧ a = n.arg ∧ t = n.receiver)
    return ts
  | _ => none

def action (n : Names) : Reader Action
  | .word name :: .lb :: .word "Symbol" :: .dot :: .word "matchAll" :: .rb :: .gt :: ts => do
    guard (name = n.regexp)
    let (v,.semi :: ts) ← StringMatchCreation.Parser.pattern ts | none
    let (k,ts) ← StringMatchCreation.Parser.total n.count (← observe n ts)
    return (⟨v,k⟩,ts)
  | _ => none

def actions (n : Names) : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_ => none
  | k+1,ts => do
    let (a,ts) ← action n ts
    return a :: (← actions n k ts)

def shadows (ts : Tokens) : Option Program := do
  let ((p,n,s),ts) ← shadowHeader ts
  let a :: rest ← actions n ts.length ts | none
  return .shadows p s (a :: rest)

def typeName : Reader Text
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" ::
      .word "String" :: .dot :: .word "prototype" :: .dot :: .word "matchAll" ::
      .comma :: .text expected :: .rp :: .semi :: ts => some (expected,ts)
  | _ => none

def erase : Tokens → Option Tokens
  | .word "delete" :: .word "RegExp" :: .dot :: .word "prototype" :: .lb ::
      .word "Symbol" :: .dot :: .word "matchAll" :: .rb :: .semi :: ts => some ts
  | _ => none

def caught (receiver : String) : Tokens → Option RegExpIterator.Pattern
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: .word s :: .dot :: .word "matchAll" ::
      .lp :: ts => do
    guard (s = receiver)
    let (p,[.rp,.semi,.rc,.rp,.semi]) ← literal ts | none
    return p
  | _ => none

def deletes (ts : Tokens) : Option Program := do
  let (expected,ts) ← typeName ts
  let ((s,value),ts) ← text (← erase ts)
  guard (fresh [] s)
  return .deletes (← caught s ts) value expected

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all RegExpExecArguments.Parser.permitted)
  let xs := ts.map Lex.Token.kind
  Parser.shadows xs <|> Parser.deletes xs

end JsProof.Test262.RegExpNewMatcher
