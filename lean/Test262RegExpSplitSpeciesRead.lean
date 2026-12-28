import Test262RegExpSplitSpeciesStatements

/-! Complete declarations and exact identifier reuse in every access
path. A named function expression holder is allocated before the
literal. An inline holder is created after the literal. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpSplitSpecies
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open RegExpWord.Parser (fresh)
open RegExpParts (Literal literal)

def reserved := ["Date","Number","assert"] ++ RegExpParts.Parser.fixed

def result (used : List String) : Reader (Option String)
  | .word "var" :: .word name :: .semi :: tail => do
    guard (fresh used name)
    return (some name,tail)
  | xs => some (none,xs)

def finish (src : Source) (n : Names) (xs : Tokens) : Option Program := do
  let body ← rows n xs.length xs
  guard (!body.isEmpty)
  return ⟨src,body⟩

def inlineHolder (base : String) : Tokens → Option Tokens
  | .word obj :: .dot :: .word "constructor" :: .gt :: .word "function" ::
      .lp :: .rp :: .lc :: .rc :: .semi :: tail => if obj = base then some tail else none
  | _ => none

def literalBody (ref : Option String) (base : String) (p : Literal)
    (xs : Tokens) : Option Program := do
  let (out,ys) ← result (base :: ref.toList ++ reserved) xs
  match ref with
  | some fn =>
    let .word name :: .dot :: .word "constructor" :: .gt :: .word holder ::
        .semi :: tail := ys | none
    guard (name = base ∧ holder = fn)
    finish (.literal p (some true)) ⟨base,.named fn,false,out⟩ tail
  | none =>
    if let some tail := inlineHolder base ys then
      finish (.literal p (some false)) ⟨base,.member,false,out⟩ tail
    else finish (.literal p none) ⟨base,.constructor,false,out⟩ ys

def receiver (ref : Option String) : Tokens → Option Program
  | .word "var" :: .word base :: .gt :: xs => do
    guard (fresh (ref.toList ++ reserved) base)
    match xs with
    | .lc :: .word "flags" :: .colon :: .text [] :: .rc :: .semi :: tail =>
      guard ref.isNone
      let (out,rest) ← result (base :: reserved) tail
      finish .ordinary ⟨base,.constructor,true,out⟩ rest
    | .word spell :: .semi :: tail => literalBody ref base (← literal spell) tail
    | _ => none
  | _ => none

def read : Tokens → Option Program
  | .word "var" :: .word fn :: .gt :: .word "function" :: .lp :: .rp ::
      .lc :: .rc :: .semi :: tail => do
    guard (fresh reserved fn)
    receiver (some fn) tail
  | xs => receiver none xs

end Parser
def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpSplitSpecies
