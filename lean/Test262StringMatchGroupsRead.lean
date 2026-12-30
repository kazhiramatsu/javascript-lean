import Test262StringMatchGroupsRun

/-! Each literal has at least one matching String method statement, each
result has at least one assertion. Reject redeclarations, wrong
receivers or result names, flag/path mismatches and trailing code. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringMatchGroups
abbrev lexAll := RegExpNameScan.lexAll
namespace Parser
open RegExpNameScan (Tokens)

open RegExpGroupView.Parser (fresh assertions)

def rows : Nat → List String → Option (String × Bool) → Bool → Tokens → Option Program
  | _,_,_,true,[] => some []
  | n+1,seen,active,used,.word "const" :: .word name :: .gt :: .literal s f :: .semi :: rest => do
    guard (fresh name seen && (active.isNone || used))
    let d := !f.isEmpty
    guard (RegExpTrack.pattern d s f).isSome
    return .literal name s d :: (← rows n (name :: seen) (some (name,d)) false rest)
  | n+1,seen,some (owner,d),_,.word "const" :: .word name :: .gt :: .text s ::
      .dot :: .word "match" :: .lp :: .word rx :: .rp :: .semi :: rest => do
    guard (fresh name seen && rx = owner)
    let (qs,tail) ← assertions name d rest.length rest
    guard (!qs.isEmpty)
    return .call name owner s qs :: (← rows n (name :: seen) (some (owner,d)) true tail)
  | _,_,_,_,_ => none

end Parser

def parse (ts : RegExpNameScan.Tokens) : Option Program := Parser.rows ts.length [] none false ts

end JsProof.Test262.StringMatchGroups
