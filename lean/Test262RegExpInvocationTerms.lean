import Test262RegExpInvocationRun

/-! An exec expression stores this and arguments, then increments
the declared count. The method invocation uses the earlier conversion
object. Every use is checked against the matching declaration. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpInvocation.Parser
open TypedArrayBrands (Reader Tokens)
open RegExpWord.Parser (fresh)
open BigIntMethod.Parser (blockEnd)

structure Input where
  source : RegExpSyntax.Literal
  receiver : String
  argument : String
  fields : StringCast.Fields
  names : Names

def before (ts : Tokens) : Option (Input × Tokens) := do
  let ((rx,pat),.word "var" :: .word count :: .gt :: .decimal 0 :: .semi :: xs) ←
    RegExpCursor.Parser.declaration ["arguments","eval"] ts | none
  guard (fresh ["arguments","eval",rx] count)
  let ((some name,some fs),.word "var" :: .word self :: .comma ::
      .word args :: .semi :: tail) ← RegExpProtocol.Parser.declaration xs | none
  let used := ["arguments","eval",rx,count]
  guard (fresh used name && fresh (name :: used) self && fresh (self :: name :: used) args)
  return (⟨pat,rx,name,fs,⟨count,self,args⟩⟩,tail)

def body (x : Input) : Tokens → Option Tokens
  | .word rx :: .dot :: .word "exec" :: .gt :: .word "function" :: .lp :: .rp :: .lc ::
      .word self :: .gt :: .word "this" :: .semi ::
      .word args :: .gt :: .word "arguments" :: .semi ::
      .word count :: .word "+=" :: .decimal 1 :: .semi ::
      .word "return" :: .word "null" :: xs => do
    guard (x.receiver = rx ∧ x.names.self = self ∧ x.names.args = args ∧ x.names.count = count)
    let .semi :: tail ← blockEnd xs | none
    return tail
  | _ => none

def call (x : Input) : Reader Method
  | .word rx :: .lb :: .word "Symbol" :: .dot :: .word method :: .rb :: .lp ::
      .word subject :: xs => do
    guard (x.receiver = rx ∧ x.argument = subject)
    match method,xs with
    | "match",.rp :: .semi :: tail => return (.matches,tail)
    | "replace",.comma :: .text value :: .rp :: .semi :: tail => return (.replace value,tail)
    | _,_ => none
  | _ => none

end JsProof.Test262.RegExpInvocation.Parser
