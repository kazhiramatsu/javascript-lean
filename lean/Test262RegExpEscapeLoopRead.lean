import Test262RegExpEscapeLoopTerms

/-! The iterator and the dense loop bind fresh lexical names. The
arrow cannot shadow an existing binding. The templates in an asserted
pair must both name that exact binding. All bodies are consumed. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpEscapeLoop
abbrev lexAll := RegExpEscapeLoopScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open RegExpIdentity.Parser (localName)

def pointUse (c expected : String) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "RegExp" :: .dot ::
      .word "escape" :: .lp :: .word x :: .rp :: .comma :: .word y :: ts => do
    guard (x = c ∧ y = expected)
    let .rc :: rest ← finish (some c) ts | none
    return rest
  | _ => none

def byPoint (used : List String) : Reader Stmt
  | .word "for" :: .lp :: .word "const" :: .word c :: .word "of" :: .word xs ::
      .rp :: .lc :: .word "const" :: .word name :: .gt :: .word "`" :: .text raw ::
      .semi :: ts => do
    guard (used.contains xs && localName used c && localName (c :: used) name)
    let t ← interpolate (c ++ ".codePointAt(0).toString(16)") raw
    return (.use xs (.points t),← pointUse c name ts)
  | _ => none

def byUnit (used : List String) : Reader Stmt
  | .word xs :: .dot :: .word "split" :: .lp :: .text [] :: .rp ::
      .dot :: .word "forEach" :: .lp :: .word c :: .word "=>" :: .lc :: ts => do
    guard (used.contains xs && localName used c)
    let (q,.rc :: .rp :: .semi :: tail) ← probes c ts | none
    return (.use xs (.each q),tail)
  | _ => none

def row (used : List String) (ts : Tokens) : Option (Stmt × Tokens) :=
  match ts with
  | .word "for" :: _ => byPoint used ts
  | .word "assert" :: _ => assertion used ts
  | _ => byUnit used ts

def rows (used : List String) (seen : Bool) : Nat → Tokens → Option Program
  | _,[] => if seen then some [] else none
  | fuel+1,.word "const" :: .word n :: .gt :: ts => do
    guard (localName ("String" :: used) n)
    let (x,.semi :: rest) ← RegExpEscape.Parser.term used ts | none
    return .core (.bind n x) :: (← rows (n :: used) seen fuel rest)
  | fuel+1,ts => do
    let (x,rest) ← row used ts
    return x :: (← rows used true fuel rest)
  | _,_ => none

end Parser
def parse (ts : Lex.Tokens) := Parser.rows [] false ts.length (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpEscapeLoop
