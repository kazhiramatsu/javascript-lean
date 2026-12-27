import Test262StringMutationTerms

/-! Every comparison has a syntactically screened Test262Error arm.
The verified executions never enter it. The parser does not permit
unrecognized statements before or after the final observation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringMutation
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)
abbrev lexAll := StringCreationScan.lexAll

namespace Parser

def term (env : Scope) (ts : Tokens) : Option Tokens := do
  if let some (_,rest) := inherits env ts then return rest
  if let .text _ :: rest := ts then return rest
  if let .word name :: rest := ts then
    if kind env name = some .primitive then return rest
  let (_,tail) ← receiver env ts
  match tail with
  | .dot :: .word "toString" :: .lp :: .rp :: rest
  | .dot :: .word "constructor" :: rest
  | .lb :: .text _ :: .rb :: rest => return rest
  | _ => return tail

def message (env : Scope) : Nat → Tokens → Option Tokens
  | 0,_ => none
  | _+1,.rp :: tail => blockEnd tail
  | n+1,.sign false :: tail => do
    message env n (← term env tail)
  | _,_ => none

def statement (env : Scope) : Reader (Scope × Action)
  | .word "var" :: .word name :: .gt :: xs => do
    guard (fresh env name)
    let ((sort,a),tail) ← declaration env name xs
    return (((name,sort) :: env,a),tail)
  | .word "delete" :: .word "String" :: .dot :: .word "prototype" :: .dot ::
      .word "toString" :: .semi :: xs => some ((env,.remove),xs)
  | .word "if" :: .lp :: xs => do
    let (a,.rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .text _ :: tail) ← test env xs | none
    return ((env,a),← message env (tail.length+1) tail)
  | ts => do
    let (a,rest) ← update env ts
    return ((env,a),rest)

def statements (env : Scope) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let ((more,a),tail) ← statement env ts
    return a :: (← statements more n tail)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let p ← Parser.statements [] ts.length (ts.map Lex.Token.kind)
  guard (p.any (fun a => match a with | .test .. => true | _ => false))
  return p

end JsProof.Test262.StringMutation
