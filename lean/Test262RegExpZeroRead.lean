import Test262RegExpZeroTerms

/-! Source order determines which object is allocated first.
The captured regular expression and the pending value are read
only after both outer bindings have been assigned. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 17000
namespace JsProof.Test262.RegExpZero
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open TypedArrayBrands (Tokens)
open RegExpClosures.Parser (safe)

def assignment (source : RegExpSyntax.Literal) (separate : Bool) (n : Names) :
    Tokens → Option Program
  | .word name :: .gt :: .text value :: .semi :: xs => do
    guard (n.slot = name)
    observe n.rx source separate (.once n.op value) xs
  | _ => none

def separate (method : String) (ts : Tokens) : Option Program := do
  let (n,.semi :: .word "var" :: .word rx :: .comma :: .word slot :: .semi :: xs) ← once ts | none
  let .word name :: .gt :: .word pattern :: .semi :: .word target :: .dot ::
    .word "exec" :: .gt :: .word fn :: .semi :: tail := xs | none
  guard (safe method && n.valid [method])
  guard (n.rx = rx ∧ slot = n.slot ∧ rx = name ∧ target = rx ∧ method = fn)
  assignment (← RegExpSyntax.literal pattern) true n tail

def adjacent (rx : String) (p : RegExpSyntax.Literal) : Tokens → Option Program
  | .word "var" :: .word slot :: .semi :: .word target :: .dot :: .word "exec" ::
      .gt :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (n,.semi :: rest) ← once xs | none
    guard (n.valid [])
    guard (n.rx = rx ∧ target = rx ∧ n.slot = slot)
    assignment p false n rest
  | .word target :: .dot :: .word "exec" :: .gt :: .word "function" ::
      .lp :: .rp :: .lc :: xs => do
    guard (target = rx)
    let .semi :: rest ← direct xs | none
    observe rx p false .direct rest
  | _ => none

def parse : Tokens → Option Program
  | .word "var" :: .word method :: .gt :: .word "function" :: .lp :: .rp :: .lc :: xs =>
    separate method xs
  | ts => do
    let ((rx,p),tail) ← RegExpCursor.Parser.declaration ["eval","arguments"] ts
    adjacent rx p tail

end Parser

def parse (ts : Lex.Tokens) := Parser.parse (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpZero
