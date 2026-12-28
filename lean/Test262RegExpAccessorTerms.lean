import Test262RegExpAccessorRun
import Test262RegExpRelationRead
import Test262RegExpFlagErrorRead

/-! The optional custom constructor is a fresh, empty function
declaration. A descriptor has just one getter, with an unconditional
throw. Its constructor is resolved independently of the expected
assert.throws argument. Diagnostic text must be a string literal. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpAccessor.Parser
open TypedArrayBrands (Reader Tokens)
open RegExpFlagError (Target)
open RegExpFlagError.Parser (declaration custom)
open RegExpMatchError.Parser (raiseBody)
open RegExpMark.Parser (localName)

def site (s : Values.Text) : Option Site :=
  if s = Assignments.ascii "constructor" then some .ctor else
  if s = Assignments.ascii "source" then some .source else
  if s = Assignments.ascii "flags" then some .flags else none

def body (name : String) (ts : Tokens) : Option (Target × Tokens) :=
  (do
    let tail ← raiseBody ts
    return (.harness,tail)) <|> (do
    guard (!name.isEmpty)
    let .lp :: .rp :: .lc :: rest := ts | none
    return (.custom,← custom name rest))

def descriptor (name : String) : Reader Definition
  | .comma :: .text s :: .comma :: .lc :: .word "get" :: .colon ::
      .word "function" :: ts => do
    let (target,.rc :: .rp :: .semi :: tail) ← body name ts | none
    return (⟨← site s,target⟩,tail)
  | _ => none

def later (obj err : String) (ds : List Definition) : Nat → Reader (List Definition)
  | k+1,.word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word name :: ts => do
    guard (obj = name)
    let (d,tail) ← descriptor err ts
    guard (!ds.any fun x => decide (x.site = d.site))
    later obj err (d :: ds) k tail
  | _,ts => do
    guard (!ds.isEmpty)
    return (ds.reverse,ts)

structure Names where
  object : String
  error : String

def declarations (obj : String) : Reader (Names × List Definition)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .lc :: .rc :: ts => do
    let (d,tail) ← descriptor "" ts
    let (ds,rest) ← later obj "" [d] tail.length tail
    return ((⟨obj,""⟩,ds),rest)
  | .lc :: .rc :: .semi :: ts => do
    let (name,tail) ← declaration ts <|> some ("",ts)
    guard (obj ≠ name)
    let (ds,rest) ← later obj name [] tail.length tail
    return ((⟨obj,name⟩,ds),rest)
  | _ => none

def setup : Reader (Names × List Definition)
  | .word "var" :: .word obj :: .gt :: ts => do
    guard (localName [] obj)
    declarations obj ts
  | _ => none

end JsProof.Test262.RegExpAccessor.Parser
