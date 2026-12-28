import Test262RegExpStatementRenderingRun

/-! One direct eval argument, one unshadowed result binding and
three complete SameValue calls. Require a digit so that the
independent renderer may replace it with a two-digit hex escape. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpStatementRendering
abbrev lexAll := RegExpUnicodeScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens)
open Values (Text)
open RegExpStatement (Form)

def disjoint (target : String) : Form → Bool
  | .classDecl name | .functionDecl name => decide (name ≠ target)
  | .block => true
  | _ => false

def inner (target : String) (s : Text) : Option Unit := do
  let p ← readScript s
  guard (disjoint target p.first)
  let [d] := p.pattern.pattern | none
  guard (48 ≤ d ∧ d < 58)
  guard (p.pattern.code = [] ∨ p.pattern.code = [103])

def proto (target : String) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "Object" ::
      .dot :: .word "getPrototypeOf" :: .lp :: .word r :: .rp :: .comma ::
      .word "RegExp" :: .dot :: .word "prototype" :: .rp :: .semi :: tail => do
    guard (target = r)
    return tail
  | _ => none

def read : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: .word "eval" :: .lp :: .text s ::
      .rp :: .semi :: tail => do
    guard (Realm.scriptIdentifier name)
    inner name s
    let .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word obj ::
        .dot :: .word "flags" :: .comma :: .text flags :: .rp :: .semi :: xs ← proto name tail
      | none
    let [.word "assert",.dot,.word "sameValue",.lp,.word alias,.dot,.word "toString",
         .lp,.rp,.comma,.text wanted,.rp,.semi] := xs | none
    guard (name = obj ∧ name = alias)
    return ⟨name,s,flags,wanted⟩
  | _ => none

end Parser
def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpStatementRendering
