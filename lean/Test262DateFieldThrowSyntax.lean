import Test262DateFieldThrowRowsLoop
import Test262RegExpPastEndScan

/-! No elisions, accessors, computed arguments or eighth parameter.
Postfix updates and throw retain their line-terminator restrictions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
namespace JsProof.Test262.DateFieldThrow
open Objects Dates
open Dates.Parameter (Site)
open GeneratorMeta (key V)
abbrev lexAll := RegExpPastEndScan.lexAll
abbrev Tokens := List Lex.Kind

def restricted : Lex.Tokens → Bool
  | [] => true
  | ⟨.word "throw",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | ⟨.word "++",_,true⟩ :: _ => false
  | _::ts => restricted ts

def listStart : Tokens → Option (Site × Tokens)
  | .word "var" :: .word "args" :: .gt :: .lb :: ts => some (.utc,ts)
  | .word "var" :: .word "funcs" :: .gt :: .lb :: ts => some (.create,ts)
  | _ => none

def fields : Nat → Tokens → Option (List Term × Tokens)
  | _,.word "bad" :: ts => some ([],ts)
  | n+1,.decimal k :: .comma :: ts => do
    let (rest,tail) ← fields n ts
    return (.nat k :: rest,tail)
  | n+1,.word "Infinity" :: .comma :: ts => do
    let (rest,tail) ← fields n ts
    return (.infinity :: rest,tail)
  | n+1,.word "NaN" :: .comma :: ts => do
    let (rest,tail) ← fields n ts
    return (.nan :: rest,tail)
  | _,_ => none

def entry : Site → Tokens → Option (List Term × Tokens)
  | .utc,.lb :: ts => do
    let (front,.rb :: tail) ← fields 6 ts | none
    return (front,tail)
  | .create,.word "function" :: .lp :: .rp :: .lc :: .word "new" :: .word "Date" ::
    .lp :: ts => do
    let (front,.rp :: .semi :: .rc :: tail) ← fields 6 ts | none
    return (front,tail)
  | _,_ => none

def groups (k : Site) : Nat → Tokens → Option (List (List Term) × Tokens)
  | _,.rb :: .semi :: ts => some ([],ts)
  | 0,_ => none
  | n+1,ts => do
    let (front,rest) ← entry k ts
    match rest with
    | .rb :: .semi :: xs => return ([front],xs)
    | .comma :: xs =>
      let (items,tail) ← groups k n xs
      return (front :: items,tail)
    | _ => none

def loopHeader (k : Site) : Tokens → Option Tokens
  | .word "for" :: .lp :: .word "var" :: .word "i" :: .gt :: .decimal 0 :: .comma ::
    .word "len" :: .gt :: .word id :: .dot :: .word "length" :: .semi ::
    .word "i" :: .word "<" :: .word "len" :: .semi :: .word "i" :: .word "++" :: .rp ::
    .word "expectThrowTypeError" :: .lp :: ts =>
    if id = (match k with | .utc => "args" | .create => "funcs") then some ts else none
  | _ => none

def callback : Site → Tokens → Bool
  | .utc,[.word "function",.lp,.rp,.lc,.word "Date",.dot,.word "UTC",.dot,.word "apply",
    .lp,.word "null",.comma,.word "args",.lb,.word "i",.rb,.rp,.semi,.rc,.comma,
    .word "i",.rp,.semi] => true
  | .create,[.word "funcs",.lb,.word "i",.rb,.rp,.semi] => true
  | _,_ => false

end JsProof.Test262.DateFieldThrow
