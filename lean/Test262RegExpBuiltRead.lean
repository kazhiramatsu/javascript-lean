import Test262RegExpBuiltRun

/-! A fresh name is read only in sameValue or notSameValue probes.
Permit typeof of source but no prescribed display spelling. The only
trailing declaration is the exact hoisted var read in the arguments. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBuilt
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open RegExpCoercion (Invocation)
open RegExpIdentity.Parser (localName endOf)
open BigIntMethod.Parser (close)

def assertion (name : String) : Reader Probe
  | .word "assert" :: .dot :: .word method :: .lp :: xs => do
    let same ← match method with
      | "sameValue" => some true
      | "notSameValue" => some false
      | _ => none
    let (typed,rest) := match xs with
      | .word "typeof" :: tail => (true,tail)
      | tail => (false,tail)
    let .word id :: .dot :: .word key :: .comma :: tail := rest | none
    guard (id = name)
    let field ← RegExpObservation.field key
    guard (visible field typed)
    let (d,more) ← StringSplit.Parser.primitive tail
    return (⟨field,typed,same,d⟩,← close none more)
  | _ => none

def assertions (name : String) (x : Invocation) : Nat → Tokens → Option (List Probe)
  | 0,ts => if endOf x.declaration ts then some [] else none
  | n+1,ts => do
    if endOf x.declaration ts then return []
    let (q,tail) ← assertion name ts
    return q :: (← assertions name x n tail)

def read : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: ts => do
    guard (localName [] name)
    let (x,.semi :: tail) ← RegExpCoercion.Parser.invocation [name] ts | none
    return ⟨x,← assertions name x tail.length tail⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpBuilt
