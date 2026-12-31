import Test262DatePeerCopyProgram
import Test262StringLiteralScan

/-! Read one pair per realm in evaluation order. The argument
constructor changes in the peer phase, but the outer constructor must
remain local. Arrow bodies are side-effect-free integer literals. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.DatePeerCopy
open Objects Dates
open Dates.FreshCopy (stamp make pair Copied)
open GeneratorMeta (key V)

abbrev lexAll := StringLiteralScan.lexAll
abbrev Tokens := List Lex.Kind

def Origin.name : Origin → String
  | .home => "Date"
  | .peer => "D"

def allowed : Lex.Tokens → Bool
  | [] => true
  | ⟨.word "=>",_,true⟩ :: _ => false
  | _ :: ts => allowed ts

def clear (s : Origin) : Tokens → Option Tokens
  | .word a :: .dot :: .word "prototype" :: .dot :: .word "toString" :: .gt ::
    .word b :: .dot :: .word "prototype" :: .dot :: .word "valueOf" :: .gt ::
    .word "null" :: .semi :: .word "var" :: ts => do
      guard (a == s.name && b == s.name)
      return ts
  | _ => none

def observe (s : Origin) : Tokens → Option (Case × Tokens)
  | .word "d" :: .gt :: .word "new" :: .word "Date" :: .lp :: .word "new" :: .word k ::
    .lp :: .decimal x :: .rp :: .rp :: .semi ::
    .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word "d" :: .dot :: .word "getTime" :: .lp :: .rp ::
    .comma :: .decimal y :: .rp :: .semi :: ts => do
      guard (k == s.name)
      return (⟨x,y⟩,ts)
  | _ => none

def phase (s : Origin) (ts : Tokens) : Option (Phase × Tokens) := do
  let (x,.word a :: .dot :: .word "prototype" :: .dot :: .word "valueOf" :: .gt ::
      .lp :: .rp :: .word "=>" :: .decimal b :: .semi :: rest) ← observe s (← clear s ts)
    | none
  guard (a == s.name)
  let (y,tail) ← observe s rest
  return (⟨x,b,y⟩,tail)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (allowed ts)
  let (a,.word "var" :: .word "D" :: .gt :: .word "$262" :: .dot :: .word "createRealm" ::
      .lp :: .rp :: .dot :: .word "global" :: .dot :: .word "Date" :: .semi :: rest) ←
    phase .home (ts.map Lex.Token.kind) | none
  let (b,[]) ← phase .peer rest | none
  return ⟨a,b⟩

end JsProof.Test262.DatePeerCopy
