import Test262StringEvalCallRun
import Test262StringFactoryInputs

/-! Exactly one plain eval call is a method argument. Shadowing,
indirect eval, multiple evaluated arguments and free references are
excluded. Direct evaluation of its inner Script is checked at execution. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000

namespace JsProof.Test262.StringEvalCall
abbrev lexAll := StringLiteralScan.lexAll

namespace Parser
open StringScripts.Parser (Scope)
open StringCalls (Method)
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (blockEnd)

def base : Reader (Base × Scope)
  | .word "if" :: xs => some ((.text [],{}),.word "if" :: xs)
  | ts => do
    let (b,env,tail) ← StringFactory.Parser.start ts
    return ((.localObject b,env),tail)

def args (env : Scope) : Nat → Reader Args
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .word "eval" :: .lp :: .text s :: .rp :: tail := ts then
      guard (LiteralEval.decode s).isSome
      match tail with
      | .rp :: xs => return (⟨[],s,[]⟩,xs)
      | .comma :: xs =>
        let (later,rest) ← StringCoercion.Parser.arguments env (xs.length+1) xs
        return (⟨[],s,later⟩,rest)
      | _ => none
    let (v,.comma :: tail) ← StringCoercion.Parser.current env ts | none
    let (next,rest) ← args env n tail
    return ({next with prior := v :: next.prior},rest)

def operation (shape : Base) (env : Scope) : Reader (Base × Method × Args)
  | .text s :: .dot :: .word name :: .lp :: xs => do
    let .text _ := shape | none
    let m ← Method.resolve name
    guard (name = m.name)
    let (a,tail) ← args env (xs.length+1) xs
    return ((.text s,m,a),tail)
  | .word receiver :: .dot :: .word name :: .lp :: xs => do
    let .localObject b := shape | none
    guard (receiver = b.instanceName)
    let m ← Method.resolve name
    guard (name = m.name)
    let (a,tail) ← args env (xs.length+1) xs
    return ((shape,m,a),tail)
  | _ => none

def diagnostic (shape : Base) (env : Scope) (m : Method) : Tokens → Option Tokens
  | .text _ :: .rp :: xs => blockEnd xs
  | .text _ :: .sign false :: .lp :: xs => do
    let ((_,k,_),.rp :: .rp :: rest) ← operation shape env xs | none
    guard (m = k)
    blockEnd rest
  | .text _ :: .sign false :: xs => do
    let ((_,k,_),.rp :: rest) ← operation shape env xs | none
    guard (m = k)
    blockEnd rest
  | _ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let ((shape,env),.word "if" :: .lp :: xs) ←
    Parser.base (StringCalls.Parser.kinds false ts) | none
  let ((r,m,args),.equal true true :: tail) ← Parser.operation shape env xs | none
  let (d,.rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: msg) ← BoxedMethod.Parser.literal tail | none
  let [] ← Parser.diagnostic shape env m msg | none
  return ⟨r,m,args,d⟩

end JsProof.Test262.StringEvalCall
