import Test262BoundMetadataTerms

set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundMetadata
open DescriptorScripts.Parser (Tokens Reader)
open Assignments (ascii)

def assignment (declare : Bool) (x : String) : Reader Command
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp ::
    .word "function" :: .lp :: .rp :: .lc :: .rc :: ts => do
    guard (localName x)
    let ((key,value),rest) ← replacement ts
    return (.fresh declare x key value,rest)
  | ts => do
    guard (declare && localName x)
    let (r,.semi :: rest) ← request ts | none
    guard (!r.chain.isEmpty)
    return (.save x r,rest)

def command : Reader Command
  | .word "function" :: .word x :: .lp :: ts => do
    guard (localName x)
    let (n,.lc :: .rc :: rest) ← parameters ts.length [] ts | none
    return (.declare x n,rest)
  | .word "var" :: .word x :: .semi :: ts => do
    guard (localName x)
    return (.reserve x,ts)
  | .word "var" :: .word x :: .gt :: ts => assignment true x ts
  | .word x :: .gt :: ts => assignment false x ts
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word x :: ts => do
    guard (localName x)
    let ((key,value),rest) ← replacement ts
    return (.change x key value,rest)
  | .word "Object" :: .dot :: .word "setPrototypeOf" :: .lp :: .word x ::
    .comma :: .lc :: .word "length" :: .colon :: ts => do
    guard (localName x)
    let (v,.rc :: .rp :: .semi :: rest) ← primitive ts | none
    return (.inheritLength x v,rest)
  | .word "assert" :: .lp :: .word "delete" :: .word x :: .dot :: .word "length" :: ts => do
    guard (localName x)
    return (.deleteLength x,← finish ts)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => observedValue ts
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "Test262Error" :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (r,.semi :: .rc :: tail) ← request ts | none
    guard (!r.chain.isEmpty)
    return (.failure r,← finish tail)
  | .word helper :: .lp :: ts => helperCall helper ts
  | _ => none

def reader : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (first,rest) ← command ts
    return first :: (← reader n rest)

def parse (ts : Lex.Tokens) : Option (List Command) := do
  guard (intact ts)
  reader ts.length (ts.map Lex.Token.kind)

theorem parsed {ts : Lex.Tokens} {p : List Command} (ok : parse ts = some p) :
    intact ts = true ∧ reader ts.length (ts.map Lex.Token.kind) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.BoundMetadata
