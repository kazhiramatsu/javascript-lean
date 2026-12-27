import Test262StringAbruptCall
import Test262StringCoercionInput

/-! Guard every name at the lexical boundary. The diagnostics are
parsed completely but bypassed on a successful path. The byte reader
retains the line restrictions on return and throw. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringAbrupt
abbrev lexAll := StringLiteralScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens)
open StringScripts.Parser (Scope)
open StringCaseChecks.Parser (diagnostic)
open StringCoercion.Parser (declarations transfer invoke)

def handler (env : Scope) : Tokens → Option (String × Values.Text)
  | .word "catch" :: .lp :: .word binder :: .rp :: .lc :: .word "if" :: .lp ::
    .word seen :: .equal true true :: .text expected :: .rp :: .lc :: xs => do
    guard (env.safe binder && binder == seen)
    let [.rc] ← diagnostic [binder] xs | none
    return (binder,expected)
  | _ => none

def program (xs : Tokens) : Option Program := do
  let ((decls,env),xs) ← declarations {} xs.length xs
  let (loan,.word "try" :: .lc :: .word "var" :: .word result :: .gt :: xs) ← transfer env xs | none
  guard (env.safe result)
  let ((key,call),.semi :: xs) ← invoke env xs | none
  let method ← StringCalls.Method.resolve key
  guard (loan.all fun p => p.2 == key)
  let (binder,msg) ← handler (env.bind result false) (← diagnostic [] xs)
  return ⟨decls,loan.map Prod.fst,method,call,result,binder,msg⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.program (StringCalls.Parser.kinds false ts)

end JsProof.Test262.StringAbrupt
