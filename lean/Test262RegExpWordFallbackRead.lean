import Test262RegExpWordFallbackRun
import Test262RegExpWordInput

/-! The helper has one primitive parameter, writes RegExp.prototype.exec,
creates the matcher and validates it before returning. Every invocation
uses the same unshadowed function binding and exactly one argument. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpWordFallback
abbrev lexAll := RegExpWordScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open RegExpWord (Argument)
open RegExpWord.Parser (fresh bindings start expected compare)

def argument : Reader Argument
  | .word "Symbol" :: .lp :: .rp :: tail => some (.symbol,tail)
  | ts => do
    let (d,rest) ← BoxedMethod.Parser.literal ts
    return (.data d,rest)

def calls (name : String) : Nat → Tokens → Option (List Argument)
  | _,[] => some []
  | n+1,.word id :: .lp :: xs => do
    guard (name = id)
    let (x,.rp :: .semi :: rest) ← argument xs | none
    return x :: (← calls name n rest)
  | _,_ => none

def helper : Reader (String × String)
  | .word "function" :: .word name :: .lp :: .word param :: .rp :: .lc ::
      .word "RegExp" :: .dot :: .word "prototype" :: .dot :: .word "exec" :: .gt ::
      .word value :: .semi :: xs => do
    guard (fresh [] name ∧ fresh [name] param ∧ value = param)
    return ((name,param),xs)
  | _ => none

def read (ts : Tokens) : Option Program := do
  let ((name,param),xs) ← helper ts
  let (b,rest) ← bindings [name,param] xs
  let (tests,.rc :: tail) ← expected b (← start b (← compare rest)) | none
  let a :: more ← calls name tail.length tail | none
  return ⟨⟨b.subject,b.global,tests⟩,a,more⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpWordFallback
