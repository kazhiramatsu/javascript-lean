import Test262RegExpControlLoop

/-! Require the var bindings for the accumulator, loop counter,
subject and match result to be distinct. The numeric source chooses
the divisor. The pattern uses the full counter. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpControl
abbrev lexAll := RegExpGuardScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (close)

def localName (used : List String) := RegExpIdentity.Parser.localName ("String" :: used)

def condition (arr : String) : Tokens → Option Tokens
  | .word "if" :: .lp :: .lp :: .word x :: .equal true false :: .word "null" :: .rp ::
      .word "||" :: .lp :: .word y :: .lb :: .decimal 0 :: .rb :: .word "!==" :: rest =>
    if x = arr ∧ y = arr then some rest else none
  | _ => none

def finish (result : String) : Tokens → Option Tokens
  | .rp :: .rp :: .lc :: .word target :: .gt :: .word "false" :: .semi :: .rc :: .rc ::
      .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word answer :: .comma ::
      .word "true" :: tail => do
    guard (target = result ∧ answer = result)
    close none tail
  | _ => none

def execution (flag idx arg : String) : Tokens → Option Unit
  | .word "var" :: .word arr :: .gt :: .lp :: .word "new" :: .word "RegExp" :: .lp ::
      .text [92,99] :: .sign false :: .word "String" :: .dot :: .word "fromCharCode" ::
      .lp :: .word n :: .rp :: .rp :: .rp :: .dot :: .word "exec" ::
      .lp :: .word value :: .rp :: .semi :: ts => do
    guard (localName [flag,idx,arg] arr && n = idx && value = arg)
    let .word expected :: rest ← condition arr ts | none
    guard (expected = arg)
    let [] ← finish flag rest | none
  | _ => none

def body (flag idx : String) : Tokens → Option Nat
  | .word "var" :: .word s :: .gt :: .word "String" :: .dot :: .word "fromCharCode" ::
      .lp :: .word n :: .word "%" :: .decimal d :: .rp :: .semi :: rest => do
    guard (localName [flag,idx] s && n = idx)
    execution flag idx s rest
    return d
  | _ => none

def read : Tokens → Option Program
  | .word "var" :: .word flag :: .gt :: .word "true" :: .semi ::
      .word "for" :: .lp :: .word "var" :: .word idx :: .gt :: .decimal lo :: .semi ::
      .word n :: .word "<=" :: .decimal hi :: .semi :: .word inc :: .question ::
      .rp :: .lc :: ts => do
    guard (localName [] flag && localName [flag] idx && n = idx && inc = idx)
    let p := Program.mk lo hi (← body flag idx ts)
    guard p.bounded
    return p
  | _ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all RegExpExecArguments.Parser.permitted)
  Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpControl
