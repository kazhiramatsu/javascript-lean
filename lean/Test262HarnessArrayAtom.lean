import Test262HarnessArrayLex

/-!
Read direct, wrapped and negative compareArray calls. A missing operand
has the value undefined. Only well-formed, side-effect-free message
expressions are admitted. Line terminators before arrows are forbidden.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessArray
open Objects Values
open Objects.Assign (indexKey lengthKey)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open TryCatch (World)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def message : Reader Message
  | ⟨.str s,_⟩::ts => some (.ordinary s,ts)
  | ⟨.word "Symbol",_⟩::⟨.lp,_⟩::⟨.str s,_⟩::⟨.rp,_⟩::ts => some (.symbol s,ts)
  | ⟨.word "true",_⟩::ts | ⟨.word "#oneBig",_⟩::ts
  | ⟨.word "Infinity",_⟩::ts | ⟨.minus,_⟩::⟨.word "Infinity",_⟩::ts
  | ⟨.number 1,_⟩::ts | ⟨.minus,_⟩::⟨.number 1,_⟩::ts
  | ⟨.tenths 0 1,_⟩::ts | ⟨.minus,_⟩::⟨.tenths 0 1,_⟩::ts
  | ⟨.lb,_⟩::⟨.rb,_⟩::ts | ⟨.lc,_⟩::⟨.rc,_⟩::ts => some (.unused,ts)
  | ⟨.lp,_⟩::⟨.rp,_⟩::⟨.arrow,false⟩::⟨.lc,_⟩::⟨.rc,_⟩::ts => some (.unused,ts)
  | _ => none

def compareCall (ts : Tokens) : Option (Test × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "compareArray",.lp] ts
  if let some ts := take [.rp] ts then return (⟨.missing,.missing,.ordinary []⟩,ts)
  let (a,ts) ← operand ts
  if let some ts := take [.rp] ts then return (⟨a,.missing,.ordinary []⟩,ts)
  let (b,ts) ← operand (← take [.comma] ts)
  if let some ts := take [.rp] ts then return (⟨a,b,.ordinary []⟩,ts)
  let (msg,ts) ← message (← take [.comma] ts)
  return (⟨a,b,msg⟩,← take [.rp] ts)

def callback (ts : Tokens) : Option (Test × Tokens) := do
  let ts ← tight (← take [.lp,.rp] ts)
  let ts ← take [.arrow] ts
  if let some ts := take [.lc] ts then
    let (call,ts) ← compareCall ts
    return (call,← take [.semi,.rc] ts)
  compareCall ts

def call (helper : Option String) (ts : Tokens) : Option (Command × Tokens) := do
  if let some ts := take [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma] ts then
    let (c,ts) ← callback ts
    let ts ← match take [.comma] ts with
      | none => some ts
      | some ts => do pure (← textToken ts).2
    return (.assertion c .raises,← take [.rp,.semi] ts)
  if let some name := helper then
    if let some ts := take [.word name,.lp] ts then
      let (c,ts) ← callback ts
      let (want,ts) ← textToken (← take [.comma] ts)
      return (.assertion c (.examine (.exactText want)),← take [.rp,.semi] ts)
  let (c,ts) ← compareCall ts
  return (.assertion c .returns,← take [.semi] ts)

def errorSearch (ts : Tokens) : Option (Text × Tokens) := do
  let ts ← take [.word "assert",.lp,.word "err",.dot,.word "message",.dot,.word "indexOf",.lp] ts
  let (needle,ts) ← textToken ts
  return (needle,← take [.rp,.word "#neq",.minus,.number 1,.rp,.semi] ts)

def symbols (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "threw",.eq,.word "false",.semi,.word "try",.lc] ts
  let (p,ts) ← compareCall ts
  let ts ← take [.semi,.rc,.word "catch",.lp,.word "err",.rp,.lc,
    .word "threw",.eq,.word "true",.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "err",.dot,.word "constructor",.comma,.word "Test262Error",.rp,.semi] ts
  let (x,ts) ← errorSearch ts
  let (y,ts) ← errorSearch ts
  let [] ← take [.rc,.word "assert",.lp,.word "threw",.rp,.semi] ts | none
  return [.assertion p (.examine (.positions x y))]

end JsProof.Test262.HarnessArray
