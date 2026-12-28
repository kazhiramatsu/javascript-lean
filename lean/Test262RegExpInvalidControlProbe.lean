import Test262RegExpInvalidControlFor

/-! Each probe calls exec on the same receiver, assigning its
result before evaluating the assertion or conditional throw.
The outer tail cannot refer to str because the empty yield does
not initialize it and var is function-scoped. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpInvalidControl.Parser
open TypedArrayBrands (Tokens Reader)

structure Locals where
  regexp : String
  wrapped : String
  result : String

def arg (n : Locals) (inside : Bool) : Reader Subject
  | .word "source" :: .dot :: .word "substring" :: .lp :: .decimal k :: .rp :: ts => do
    guard (k ≤ 9007199254740992)
    return (.part k,ts)
  | .word "source" :: ts => some (.source,ts)
  | .word "letter" :: ts => some (.letter,ts)
  | .text s :: ts => some (.text s,ts)
  | .word s :: ts => if inside ∧ s = n.wrapped then some (.wrapped,ts) else none
  | _ => none

def errorBlock : Tokens → Option Tokens
  | .rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
      .word "`" :: .rp :: .semi :: .rc :: tail => some tail
  | _ => none

def expect (n : Locals) (inside : Bool) : Reader Guard
  | .word "assert" :: .dot :: .word k :: .lp :: .word result :: .comma ::
      .word "null" :: .comma :: .word "`" :: .rp :: .semi :: ts => do
    guard (result = n.result)
    match k with
    | "sameValue" => return (.sameNull,ts)
    | "notSameValue" => return (.different,ts)
    | _ => none
  | .word "if" :: .lp :: .word result :: .equal true false :: .word "null" :: ts => do
    guard (result = n.result)
    return (.different,← errorBlock ts)
  | .word "if" :: .lp :: .word s :: .word "!==" :: .word "letter" :: .logical .andOp ::
      .word result :: .word "!==" :: .word "null" :: ts => do
    guard (inside ∧ s = n.wrapped ∧ result = n.result)
    return (.unlessEqual,← errorBlock ts)
  | _ => none

def command (n : Locals) (inside : Bool) : Reader Probe
  | .word result :: .gt :: .word receiver :: .dot :: .word "exec" :: .lp :: ts => do
    guard (result = n.result ∧ receiver = n.regexp)
    let (x,.rp :: .semi :: ts) ← arg n inside ts | none
    let (g,ts) ← expect n inside ts
    return (⟨x,g⟩,ts)
  | _ => none

def commands (n : Locals) (inside : Bool) : Nat → Reader (List Probe)
  | _,.rc :: ts => some ([],ts)
  | 0,_ => none
  | k+1,ts => do
    let (q,rest) ← command n inside ts
    let (tail,rest) ← commands n inside k rest
    return (q :: tail,rest)

def readCommands (g rx c wrapped : String) : Tokens → Option (Guard × List Probe × List Probe)
  | .word "var" :: .word result :: rest => do
    guard (names [wrapped,c,rx,g] result)
    let n := Locals.mk rx wrapped result
    let (⟨.wrapped,first⟩,xs) ← command n true (.word result :: rest) | none
    let (before,ts) ← commands n true 6 xs
    let (after,[]) ← commands n false 6 ts | none
    guard (!after.isEmpty)
    return (first,before,after)
  | _ => none

end JsProof.Test262.RegExpInvalidControl.Parser
