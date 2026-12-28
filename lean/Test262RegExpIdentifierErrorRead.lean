import Test262RegExpIdentifierErrorRun
import Test262RegExpUnicodeScan

/-! The only callback instruction returns the new RegExp. A line
terminator between return and new would make it unreachable. Check
the joined stream too, including block comments across lexical cuts. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpIdentifierError
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open TypedArrayBrands (Tokens Reader)
open Objects.RegExpFault (Input)

def permission : Lex.Tokens → Bool
  | [] => true
  | token :: rest => match token.kind with
    | .word "return" => !rest.head?.any Lex.Token.line && permission rest
    | _ => permission rest

def options : Reader (Option Values.Text)
  | .rp :: tail => some (none,tail)
  | .comma :: .text f :: .rp :: tail => do
    guard (f = [] ∨ f = [117])
    return (some f,tail)
  | _ => none

def row : Reader Input
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "SyntaxError" :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: .word "return" :: .word "new" ::
      .word "RegExp" :: .lp :: .text s :: ts => do
    let (f,.semi :: .rc :: .rp :: .semi :: tail) ← options ts | none
    return (⟨s,f⟩,tail)
  | _ => none

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | k+1,ts => do
    let (x,tail) ← row ts
    return x :: (← rows k tail)
  | _,_ => none

end Parser
theorem Parser.split_return :
    Parser.permission (⟨.word "return",n,false⟩ :: ⟨k,m,true⟩ :: rest) = false := rfl

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty && Parser.permission ts)
  Parser.rows ts.length (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpIdentifierError
