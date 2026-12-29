import Test262JSONRawRun
import Test262JSONForwardAppendLex

/-! Reuse the decimal scanner with contiguous exponents. BigInt digits
and single-identifier template substitutions have separate forms.
Whitespace never joins parts of a numeric literal. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONRaw
open Values (Text)
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader)
open JSONForwardAppend (symbol chunk)
open ObjectBox.Scanner (digits)

def template (cs : List Char) : Option (Input × List Char) := do
  let (a,'$'::'{'::cs) ← chunk cs | none
  let (name,'}'::cs) ← symbol cs | none
  let (b,'`'::cs) ← chunk cs | none
  return ([.word "#template",.str a,.word name,.str b],cs)

def numeric (c : Char) (cs : List Char) : Option (Input × List Char) := do
  let (_,tail) := digits cs
  if let 'n'::_ := tail then ObjectBox.Scanner.numeric c cs
  else JSONStringNumber.decimal c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    if digit c || c.toNat = 96 then
      let (tokens,rest) ← if digit c then numeric c cs else template cs
      return ObjectBox.Scanner.emit line tokens (← scan n false rest)
    let (part,rest) ← NumberRange.piece line c cs
    return part.emit line (← scan n part.after rest)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => JsProof.reject "rawJSON" "unsupported raw JSON token"

def separated (ts : Tokens) : Option Input := do
  guard (ts.all fun t => !(t.line && decide (t.lexeme = .arrow)))
  JSONReviver.separated ts

def argument : Reader Argument
  | .word "Symbol" :: .lp :: .str s :: .rp :: ts => some (.symbol (some s),ts)
  | .word "Symbol" :: .lp :: .rp :: ts => some (.symbol none,ts)
  | .word "undefined" :: ts => some (.plain .undef,ts)
  | .word "null" :: ts => some (.plain .null,ts)
  | .word "true" :: ts => some (.plain (.flag true),ts)
  | .word "false" :: ts => some (.plain (.flag false),ts)
  | .word "#big" :: .number n :: ts => some (.plain (.big n),ts)
  | .minus :: .word "#big" :: .number n :: ts => some (.plain (.big (-(n : Int))),ts)
  | .str xs :: ts => some (.plain (.text xs),ts)
  | .lb :: .rb :: ts => some (.empty true,ts)
  | .lc :: .rc :: ts => some (.empty false,ts)
  | ts => do
    let (x,rest) ← JSONStringNumber.operand ts
    return (.number x,rest)

def call : Reader Argument
  | .word "JSON" :: .dot :: .word "rawJSON" :: .lp :: ts => do
    let (a,.rp :: rest) ← argument ts | none
    return (a,rest)
  | _ => none

end JsProof.Test262.JSONRaw
