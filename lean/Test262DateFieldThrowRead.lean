import Test262DateFieldThrowSyntax

/-! The two diagnostic string fragments surround primitive additions.
The failure sentinel inside try is unreachable on the proved path. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
namespace JsProof.Test262.DateFieldThrow
open Objects Dates
open Dates.Parameter (Site)
open GeneratorMeta (key V)

def guarded : Tokens → Option Tokens
  | .word "function" :: .word "expectThrowTypeError" :: .lp :: .word "f" :: .comma ::
    .word "i" :: .rp :: .lc :: .word "try" :: .lc :: .word "f" :: .lp :: .rp :: .semi ::
    .word "throw" :: .word "new" :: .word "Error" :: .lp :: .text _ :: .rp :: .semi ::
    .rc :: .word "catch" :: .lp :: .word "e" :: .rp :: .lc :: ts => some ts
  | _ => none

def comparison : Tokens → Option (Nat × Tokens)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "e" :: .comma ::
    .decimal n :: .comma :: .text a :: .sign false :: .word "i" :: .sign false ::
    .text b :: .sign false :: .word "e" :: .rp :: .semi :: .rc :: .rc :: ts =>
    if a.length + b.length ≤ 256 then some (n,ts) else none
  | _ => none

def objectStart : Tokens → Option (Nat × Nat × Tokens)
  | .word "var" :: .word "bad" :: .gt :: .lc ::
    .word "toString" :: .colon :: .word "function" :: .lp :: .rp :: .lc ::
    .word "throw" :: .decimal text :: .semi :: .rc :: .comma ::
    .word "valueOf" :: .colon :: .word "function" :: .lp :: .rp :: .lc ::
    .word "throw" :: .decimal numeric :: .semi :: .rc :: .rc :: .semi :: ts =>
    some (text,numeric,ts)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  let (expected,us) ← comparison (← guarded (ts.map Lex.Token.kind))
  let (a,b,vs) ← objectStart us
  let (site,ws) ← listStart vs
  let (rows,xs) ← groups site 64 ws
  guard (!rows.isEmpty && small expected && small a && small b)
  guard (callback site (← loopHeader site xs))
  return ⟨site,a,b,expected,rows⟩

end JsProof.Test262.DateFieldThrow
