import Test262HarnessVerifyRun

/-!
The reader keeps the argument count separate from the value undefined.
Only explicit value requests can reach the diagnostic check. Numeric
tokens distinguish both zero signs and NaN. Identifiers must resolve in
the projected realm and intrinsic property names are restricted there.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessVerify
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (asValue)
open HarnessArray (Decision)
open TryCatch (World)
open DescriptorScripts (readKey)
open HarnessProbe (small)

def lex := HarnessProbe.lex

def numeric : Read Datum
  | ⟨.word "NaN",_⟩::ts => some (.number .nan,ts)
  | ⟨.minus,_⟩::⟨.number 0,_⟩::ts => some (.number .negZero,ts)
  | ts => do
    let (n,ts) ← small ts
    return (.number (.ofNat n),ts)

def receiver : Read Receiver
  | ⟨.word "Object",_⟩::ts => some (.ctor,ts)
  | ⟨.lc,_⟩::⟨.rc,_⟩::ts => some (.literal,ts)
  | ⟨.word "sample",_⟩::ts => some (.sample,ts)
  | ⟨.word "obj",_⟩::ts => some (.obj,ts)
  | ⟨.word "object",_⟩::ts => some (.object,ts)
  | _ => none

def expected : Read Expected
  | ⟨.word "undefined",_⟩::ts => some (.absent,ts)
  | ⟨.word "null",_⟩::ts => some (.unsupported .null,ts)
  | ⟨.word "true",_⟩::ts => some (.unsupported (.flag true),ts)
  | ⟨.str s,_⟩::ts => some (.unsupported (.text s),ts)
  | ⟨.number n,_⟩::ts => do
    guard (n ≤ 999)
    return (.unsupported (.number (.ofNat n)),ts)
  | ⟨.word "Symbol",_⟩::ts => do
    return (.symbol,← take [.lp,.number 1,.rp] ts)
  | ⟨.lc,_⟩::⟨.rc,_⟩::ts => some (.empty,ts)
  | ts => do
    let (d,ts) ← numeric (← take [.lc,.word "value",.colon] ts)
    return (.value d,← take [.rc] ts)

def call (ts : Tokens) : Option (Call × Tokens) := do
  let ts ← take [.word "verifyProperty",.lp] ts
  if let some rest := take [.rp] ts then return (.short false none,rest)
  if let some rest := take [.word "Object",.rp] ts then return (.short true none,rest)
  let (base,ts) ← receiver ts
  let (x,ts) ← textToken (← take [.comma] ts)
  if let .ctor := base then
    if let some rest := take [.rp] ts then return (.short true (some x),rest)
  let (d,ts) ← expected (← take [.comma] ts)
  return (.provided base x d,← take [.rp] ts)

def declaration (ts : Tokens) : Option (Setup × Tokens) := do
  if let some rest := take [.word "var",.word "sample",.eq,.lc] ts then
    if let some t := take [.word "foo",.colon] rest then
      let (n,t) ← small t
      return (.data n,← take [.rc,.semi] t)
    let t ← take [.word "bar",.colon,.word "undefined",.comma,.word "get",
      .word "baz",.lp,.rp,.lc,.rc,.rc,.semi] rest
    return (.missing,t)
  if let some rest := take [.word "var",.word "obj",.eq,.lc,.word "a",.colon] ts then
    let (a,rest) ← numeric rest
    let (b,rest) ← numeric (← take [.comma,.word "b",.colon] rest)
    return (.numbers a b,← take [.comma,.rc,.semi] rest)
  return (.empty,ts)

end JsProof.Test262.HarnessVerify
