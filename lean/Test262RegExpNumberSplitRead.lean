import Test262RegExpNumberSplitBlock
import Test262RegExpScan

/-! Only closed numeric calls and complete assertions. A regexp
literal can contain basic decimal punctuation and Unicode escapes.
Its flags are absent or exactly g. A string construction has no
flag argument. Both require successful legacy-compatible parsing. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpNumberSplit
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open RegExpTextSeparator (Source)

def hex (c : Char) :=
  ('0' ≤ c && c ≤ '9') || ('A' ≤ c && c ≤ 'F') || ('a' ≤ c && c ≤ 'f')

def chars : List Char → Bool
  | [] => true
  | '\\' :: 'u' :: a :: b :: c :: d :: cs => hex a && hex b && hex c && hex d && chars cs
  | '\\' :: '.' :: cs => chars cs
  | c :: cs => (('0' ≤ c && c ≤ '9') || c == 'e' || c == '-') && chars cs

def source (xs : List Char) (global construct : Bool) : Option Source := do
  guard (!xs.isEmpty && xs.length ≤ 64 && chars xs)
  return ⟨xs.map Char.toNat,global,construct⟩

def literal (raw : String) : Option Source := do
  let '/' :: cs := bytes raw | none
  match cs.reverse with
  | 'g' :: '/' :: rev => source rev.reverse true false
  | '/' :: rev => source rev.reverse false false
  | _ => none

def create : Reader Source
  | .word "new" :: .word "RegExp" :: .lp :: .text t :: .rp :: ts => do
    guard (t.all fun c => c < 128)
    return (← source (t.map Char.ofNat) false true,ts)
  | .word raw :: ts => do return (← literal raw,ts)
  | _ => none

def assignment : Tokens → Option Tokens
  | .word "Number" :: .dot :: .word "prototype" :: .dot :: .word "split" :: .gt ::
      .word "String" :: .dot :: .word "prototype" :: .dot :: .word "split" :: .semi :: ts =>
    some ts
  | _ => none

def declaration : Reader String
  | .word "var" :: .word name :: .gt :: ts => do
    guard (Realm.scriptIdentifier name)
    return (name,ts)
  | _ => none

def number (negative : Bool) : Reader RoundMV.Literal
  | .decimal c :: ts => some (⟨negative,c,0⟩,ts)
  | .fraction c e :: ts => some (⟨negative,c,e⟩,ts)
  | _ => none

def argument : Reader RoundMV.Literal
  | .lp :: .sign sign :: ts => number sign ts
  | .lp :: ts => number false ts
  | _ => none

def invoke (input : String) : Reader RoundMV.Literal :=
  fun ts => do
    let (n,.rp :: .dot :: .word "split" :: .lp :: .word arg :: rest) ← argument ts | none
    guard (arg = input)
    return (n,rest)

def bound : Reader (Option Text)
  | .comma :: .word "eval" :: .lp :: .text t :: .rp :: .rp :: .semi :: ts => do
    guard (LiteralEval.decode t).isSome
    return (some t,ts)
  | .rp :: .semi :: ts => some (none,ts)
  | _ => none

def program (ts : Tokens) : Option Program := do
  let (input,xs) ← declaration ts
  let (re,.semi :: xs) ← create xs | none
  let (result,rest) ← declaration (← assignment xs)
  guard (input ≠ result)
  let (n,next) ← invoke input rest
  let (limit,obs) ← bound next
  let .literal expect ← StringSplit.Parser.observe {} result obs | none
  return ⟨re,n,limit,expect⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.program (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpNumberSplit
