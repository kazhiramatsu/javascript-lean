import Test262RegExpSpaceLoopRun

/-! Read a dense numeric array, a bounded postfix increment and
two strict equality guards. A trailing comma is permitted, an
elision would change HasProperty and is rejected. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpSpaceLoop.Parser
open Values (Text)
open TypedArrayBrands (Reader Tokens)

def declaration : Reader String
  | .word "var" :: .word id :: .semi :: ts => some (id,ts)
  | _ => none

def names (ts : Tokens) : Option (Names × Tokens) := do
  let (a,ts) ← declaration ts
  let (b,ts) ← declaration ts
  let (c,ts) ← declaration ts
  let (d,.word "var" :: .word table :: .gt :: .lb :: rest) ← declaration ts | none
  return (⟨a,b,c,d,table⟩,rest)

def entries : Nat → Reader (List Nat)
  | _,.rb :: .semi :: ts => some ([],ts)
  | _,.decimal n :: .rb :: .semi :: ts => some ([n],ts)
  | k+1,.decimal n :: .comma :: ts => do
    let (ns,tail) ← entries k ts
    return (n::ns,tail)
  | _,_ => none

def counter (x : Names) : Reader Nat
  | .word "for" :: .lp :: .word a :: .gt :: .decimal 0 :: .semi :: .word b ::
      .logical .coalesce :: .decimal stop :: .semi :: .word c :: .question ::
      .rp :: .lc :: ts => do
    guard (a = x.cursor ∧ b = x.cursor ∧ c = x.cursor)
    return (stop,ts)
  | _ => none

def skipped (x : Names) : Reader Nat
  | .word "if" :: .lp :: .word name :: .equal true false :: .decimal n :: .rp ::
      .lc :: .word "continue" :: .semi :: .rc :: ts => do
    guard (name = x.cursor)
    return (n,ts)
  | _ => none

def build (x : Names) : Tokens → Option Tokens
  | .word dest :: .gt :: .word "String" :: .dot :: .word "fromCharCode" :: .lp ::
      .word arg :: .rp :: .semi :: ts => do
    guard (dest = x.subject ∧ arg = x.cursor)
    return ts
  | _ => none

def substitution (x : Names) : Reader Text
  | .word result :: .gt :: .word subject :: .dot :: .word "replace" :: .lp ::
      .word "/\\S+/g" :: .comma :: .text value :: .rp :: .semi :: ts => do
    guard (result = x.result ∧ subject = x.subject)
    return (value,ts)
  | _ => none

def compare (x : Names) : Tokens → Option Tokens
  | .word "if" :: .lp :: .word src :: .dot :: .word "indexOf" :: .lp :: .word arg ::
      .rp :: .word ">=" :: .decimal 0 :: .rp :: .lc :: ts => do
    guard (src = x.table ∧ arg = x.cursor)
    return ts
  | _ => none

end JsProof.Test262.RegExpSpaceLoop.Parser
