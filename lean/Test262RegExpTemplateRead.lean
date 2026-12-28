import Test262RegExpTemplateRun
import Test262RegExpUnicodeScan
import Test262RegExpWordInput

/-! Closed flag loops over literal lists. Distinct lexical variables
bind the source, flag and receiving RegExp. No shadowed assertion or
constructor, iteration write, extra statement or trailing input. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTemplate
open Values (Text)
abbrev lexAll := RegExpUnicodeScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)

def localName (used : List String) (name : String) :=
  RegExpWord.Parser.fresh (["RegExp","assert"] ++ used) name

def method : String → Option Bool
  | "replace" => some false
  | "replaceAll" => some true
  | _ => none

def flags : Nat → Reader (List Text)
  | _,.text f :: .rb :: rest => some ([f],rest)
  | n+1,.text f :: .comma :: ts => do
    let (more,rest) ← flags n ts
    return (f :: more,rest)
  | _,_ => none

def row (name : String) : Reader Row
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .text expected :: .comma ::
      .text subject :: .dot :: .word m :: .lp :: .word re :: .comma :: .text template ::
      .rp :: .rp :: .semi :: rest => do
    guard (name = re)
    return (⟨⟨← method m,subject,template⟩,expected⟩,rest)
  | _ => none

def rows (name : String) : Nat → Reader (List Row)
  | _,.rc :: rest => some ([],rest)
  | n+1,ts => do
    let (a,ts) ← row name ts
    let (more,rest) ← rows name n ts
    return (a :: more,rest)
  | _,_ => none

def batch (source : String) : Reader Batch
  | .word "for" :: .lp :: .word "let" :: .word flag :: .word "of" :: .lb :: ts => do
    guard (localName [source] flag)
    let (fs,.rp :: .lc :: .word "let" :: .word name :: .gt :: .word "new" :: .word "RegExp" ::
        .lp :: .word s :: .comma :: .word f :: .rp :: .semi :: tail) ← flags ts.length ts | none
    guard (localName [source,flag] name && decide (s = source ∧ f = flag))
    let (rs,rest) ← rows name tail.length tail
    guard (!rs.isEmpty)
    return (⟨fs,rs⟩,rest)
  | _ => none

def loops (source : String) : Nat → Tokens → Option (List Batch)
  | _,[] => some []
  | n+1,ts => do
    let (b,tail) ← batch source ts
    return b :: (← loops source n tail)
  | _,_ => none

def read : Tokens → Option Program
  | .word "let" :: .word name :: .gt :: .text s :: .semi :: ts => do
    guard (localName [] name && !ts.isEmpty)
    return ⟨s,← loops name ts.length ts⟩
  | _ => none

end Parser
def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpTemplate

