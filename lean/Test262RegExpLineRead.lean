import Test262RegExpLineRun
import Test262RegExpScan
import Test262GlobalNames

/-! All source tokens in the live and unreachable branches must
parse. No alias, user callable or computed name may replace eval,
the caught exception or either referenced constructor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpLine

def lexAll (body : String) := RegExpScan.lexCut body "" body

namespace Parser
open Values (Text)
open TypedArrayBrands (Reader Tokens)

def invocation : Reader Text
  | .word "eval" :: .lp :: .text s :: .rp :: tail => some (s,tail)
  | _ => none

def assertion : Tokens → Option Program
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "SyntaxError" ::
      .comma :: .word "function" :: .lp :: .rp :: .lc :: tail => do
    let (s,[.semi,.rc,.rp,.semi]) ← invocation tail | none
    return ⟨s,.throws⟩
  | _ => none

def failed (s : Text) : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
      .text _ :: .sign false :: .lp :: xs => do
    let (same,.dot :: .word "source" :: .rp :: .rp :: .semi :: .rc :: tail) ← invocation xs | none
    guard (s = same)
    return tail
  | _ => none

def alternative (name : String) : Tokens → Option Unit
  | [.word "throw",.word "new",.word "Test262Error",.lp,.text _,.sign false,
      .lp,.word id,.rp,.rp,.semi,.rc,.rc] => do
    guard (id = name)
    return ()
  | _ => none

def handler : Tokens → Option Bool
  | .word "catch" :: .lp :: .word id :: .rp :: .lc ::
      .word "if" :: .lp :: .lp :: .word ref :: .word "instanceof" ::
      .word "SyntaxError" :: .rp :: .word "!==" :: .word expected :: .rp :: .lc :: xs => do
    guard (Realm.scriptIdentifier id && ref == id)
    alternative id xs
    match expected with
    | "true" => some true
    | "false" => some false
    | _ => none
  | _ => none

def group : Tokens → Option Program
  | .word "try" :: .lc :: tail => do
    let (s,.dot :: .word "source" :: .semi :: xs) ← invocation tail | none
    let next ← failed s xs
    return ⟨s,.catches (← handler next)⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program :=
  let kinds := ts.map Lex.Token.kind
  Parser.assertion kinds <|> Parser.group kinds

end JsProof.Test262.RegExpLine
