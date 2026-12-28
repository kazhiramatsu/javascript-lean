import Test262RegExpSplitForeignRun

/-! A single fresh realm, one generated function and one checked split.
The constructor body is parsed at CreateDynamicFunction. The observed
prototype may be the other realm's intrinsic or the caller's. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 17000
namespace JsProof.Test262.RegExpSplitForeign
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open RegExpWord.Parser (fresh)
open RegExpSplitBorrow.Parser (fixed species)
open RegExpProtocol.Parser (computed)
open BigIntMethod.Parser (close)

def target (realm : String) : Reader Bool
  | .word "Object" :: .dot :: .word "prototype" :: xs => some (false,xs)
  | .word base :: .dot :: .word "Object" :: .dot :: .word "prototype" :: xs =>
    if base = realm then some (true,xs) else none
  | _ => none

def replacement (realm : String) (ts : Tokens) : Option (Override × Tokens) := do
  if let some (other,tail) := target realm ts then return (.object other,tail)
  let (d,tail) ← BoxedMethod.Parser.literal ts
  return (.primitive d,tail)

def input (realm shared : String) : Reader (Input × String)
  | .word "var" :: .word ctor :: .gt :: .word "new" :: .word ref :: .dot ::
      .word "Function" :: .lp :: .text text :: .rp :: .semi ::
      .word fn :: .dot :: .word "prototype" :: .gt :: xs => do
    guard (ref = realm ∧ fn = ctor ∧ fresh (realm :: fixed) ctor)
    let (v,.semi :: tail) ← replacement realm xs | none
    return ((⟨shared,text,v⟩,ctor),tail)
  | _ => none

def split (realm ctor : String) : Reader RegExpParts.Literal
  | .word "var" :: .word rx :: .gt :: .word pattern :: .semi ::
      .word name :: .dot :: .word "constructor" :: .gt ::
      .word "function" :: .lp :: .rp :: .lc :: .rc :: .semi :: xs => do
    guard (name = rx ∧ fresh (ctor :: realm :: fixed) rx)
    let .gt :: .word fn :: .semi :: .word id :: xs ← species rx xs | none
    guard (fn = ctor ∧ id = rx)
    let .lp :: .rp :: .semi :: tail ← computed .split xs | none
    return (← RegExpParts.literal pattern,tail)
  | _ => none

def observe (realm shared : String) : Tokens → Option Bool
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "Object" :: .dot ::
      .word "getPrototypeOf" :: .lp :: .word ref :: .dot :: .word key :: .rp ::
      .comma :: xs => do
    guard (ref = realm ∧ key = shared)
    let (other,rest) ← target realm xs
    let [] ← close none rest | none
    return other
  | _ => none

def read : Tokens → Option Program
  | .word "var" :: .word realm :: .gt :: .word "$262" :: .dot :: .word "createRealm" ::
      .lp :: .rp :: .dot :: .word "global" :: .semi :: .word ref :: .dot ::
      .word shared :: .gt :: .word "null" :: .semi :: xs => do
    guard (ref = realm ∧ fresh fixed realm ∧ fresh fixed shared)
    let ((x,c),xs) ← input realm shared xs
    let (p,xs) ← split realm c xs
    return ⟨x,p,← observe realm shared xs⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpSplitForeign
