import Test262RegExpGroupsTerms

/-! Every row is a group assignment, a replacement and the two
assertions in source order. A line break before ++ is rejected. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpGroups
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BoxedMethod.Parser (literal)
open BigIntMethod.Parser (close)
open RegExpWord.Parser (fresh)
open RegExpCallback.Parser (fixed)
open RegExpProtocol.Parser (computed)
open Values (Text)

def input : Reader Input
  | .lc :: .rc :: xs => some (.object,xs)
  | xs => do
    let (d,tail) ← literal xs
    return (.datum d,tail)

def call (rx fn : String) : Reader Text
  | .word obj :: xs => do
    guard (obj = rx)
    let .lp :: .text s :: .comma :: .word name :: .rp :: .semi :: tail ← computed .replace xs
      | none
    guard (name = fn)
    return (s,tail)
  | _ => none

def post (name : String) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word lhs :: .comma :: xs => do
    guard (lhs = name)
    return xs
  | _ => none

def row (n : Names) (rx fn : String) : Reader Row
  | .word target :: .gt :: xs => do
    guard (target = n.group)
    let (value,.semi :: xs) ← input xs | none
    let (s,tail) ← call rx fn xs
    let (d,tail) ← literal (← post n.count tail)
    let (want,last) ← item n.group (← post n.last (← close none tail))
    return (⟨value,s,d,want⟩,← close none last)
  | _ => none

def more (n : Names) (rx fn : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | k+1,xs => do
    let (p,tail) ← row n rx fn xs
    return p :: (← more n rx fn k tail)
  | _,_ => none

def read : Tokens → Option Program
  | .word "var" :: .word group :: .semi :: xs => do
    guard (fresh fixed group)
    let ((rx,source,fields),xs) ← matcher group xs
    let (n,xs) ← declarations rx group xs
    let (fn,xs) ← callback rx n xs
    let (p,xs) ← row n rx fn xs
    return ⟨n,source,fields,p :: (← more n rx fn xs.length xs)⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all RegExpExecArguments.Parser.permitted)
  Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpGroups
