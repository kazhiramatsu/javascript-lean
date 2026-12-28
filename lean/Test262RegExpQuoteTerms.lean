import Test262RegExpQuoteRun
import Test262GlobalNames

/-! The generated expression has an exact opening slash and a
matching delimiter and flags. A direct eval call has one argument.
Rows consume either a boolean SameValue comparison or assert with
an optional negation and inert message literal. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000
namespace JsProof.Test262.RegExpQuote.Parser
open TypedArrayBrands (Reader Tokens)
open Values (Text)
open BigIntMethod.Parser (close)
open RegExpNameCreate (Source)

def input : Reader Source
  | .word "new" :: .word "RegExp" :: .lp :: .text pattern :: .rp :: xs =>
    some (⟨false,⟨pattern,none⟩⟩,xs)
  | .word body :: xs => do
    let p ← split ((bytes body).map Char.toNat)
    return (⟨true,⟨p.pattern,some p.flags⟩⟩,xs)
  | _ => none

def expression (flags : Text) : Reader Source
  | .word "eval" :: .lp :: .text [47] :: .sign false :: ts => do
    let (s,.dot :: .word "source" :: .sign false :: .text ending :: .rp :: .semi :: xs) ← input ts | none
    guard (s.args.code = flags ∧ ending = 47 :: flags)
    return (s,xs)
  | _ => none

def invoke (name : String) : Reader Text
  | .word ref :: .dot :: .word "test" :: .lp :: .text s :: .rp :: ts => do
    guard (ref = name)
    return (s,ts)
  | _ => none

def row (name : String) : Reader Row
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (s,.comma :: .word b :: xs) ← invoke name ts | none
    guard (b = "true" ∨ b = "false")
    return (⟨s,b == "true"⟩,← close none xs)
  | .word "assert" :: .lp :: .bang :: ts => do
    let (s,xs) ← invoke name ts
    return (⟨s,false⟩,← close none xs)
  | .word "assert" :: .lp :: ts => do
    let (s,xs) ← invoke name ts
    return (⟨s,true⟩,← close none xs)
  | _ => none

def rows (name : String) : Nat → Reader (List Row)
  | 0,_ => none
  | n+1,ts => do
    match ts with
    | .word "assert" :: _ =>
      let (r,xs) ← row name ts
      let (rs,tail) ← rows name n xs
      return (r::rs,tail)
    | _ => return ([],ts)

end JsProof.Test262.RegExpQuote.Parser
