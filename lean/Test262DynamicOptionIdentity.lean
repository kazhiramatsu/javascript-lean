import Test262DynamicOptionLaunch
import Test262DynamicOptionScan

/-!
A single failing import followed by a negative fulfillment arm, a captured-identity assertion in the rejection arm and the terminal $DONE pair. The argument of throw must be on the same line. Neither occurrence of the expected object can be the catch parameter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Fault.Read
open Values
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleAsync.Read (name take sameLine)

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def throwing (err : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.lc,.word "throw"] ts
  guard (sameLine t)
  take [.word err,.semi,.rc] t

def throwsSpecifier (err : String) (ts : Tokens) : Option (Call × Tokens) := do
  let t ← take [.word "import",.lp,.lc,.word "toString",.colon,.word "function",.lp,.rp] ts
  let t ← take [.rc,.comma] (← throwing err t)
  if let some rest := take [.lc,.rc,.comma,.rp] t then
    return (⟨.throwing,.plain⟩,rest)
  return (⟨.throwing,.omitted⟩,← take [.rp] t)

def getter (err : String) (ts : Tokens) : Option (Options × Tokens) := do
  let t ← take [.word "get",.word "with",.lp,.rp] ts
  return (.withGetter,← throwing err t)

def ownKeys (err : String) (ts : Tokens) : Option (Options × Tokens) := do
  let t ← take [.word "with",.colon,.word "new",.word "Proxy",.lp,.lc,.rc,.comma,.lc,
    .word "ownKeys",.colon,.word "function",.lp,.rp] ts
  return (.proxy .abrupt,← take [.comma,.rc,.rp] (← throwing err t))

def throwsField (err : String) (ts : Tokens) : Option (Call × Tokens) := do
  let (x,t) ← name (← take [.word "var"] ts)
  guard (x != err)
  let t ← take [.eq,.lc] t
  let (setup,t) ← getter err t <|> ownKeys err t
  let ⟨.str path,_⟩ :: t ← take [.rc,.semi,.word "import",.lp] t | none
  return (⟨.text path,setup⟩,← take [.comma,.word x,.rp] t)

def throwsEntry (err : String) (ts : Tokens) : Option (Call × Tokens) := do
  let ⟨.str path,_⟩ :: t ← take [.word "import",.lp] ts | none
  let ⟨.str k,_⟩ :: t ← take [.comma,.lc,.word "with",.colon,.lc,.word "get"] t | none
  let t ← throwing err (← take [.lp,.rp] t)
  return (⟨.text path,.entryGetter k⟩,← take [.rc,.rc,.rp] t)

def secondThen (ts : Tokens) : Option Tokens :=
  take [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] ts

def compareIdentity (err : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.dot,.word "then",.lp,.word "function",.lp,.rp,.lc,.word "throw"] ts
  guard (sameLine t)
  let ⟨.str _,_⟩ :: t ← take [.word "new",.word "Test262Error",.lp] t | none
  let (caught,t) ← name (← take [.rp,.semi,.rc,.comma,.word "function",.lp] t)
  guard (caught != err)
  let t ← take [.rp,.lc,.word "assert",.dot,.word "sameValue",.lp] t
  let t ← take [.word caught,.comma,.word err] t <|> take [.word err,.comma,.word caught] t
  secondThen (← take [.rp,.semi,.rc,.rp] t)

def single (ts : Tokens) : Option Program := do
  let (err,t) ← name (← take [.word "var"] ts)
  let t ← take [.eq,.word "new",.word "Test262Error",.lp,.rp,.semi] t
  let (c,t) ← throwsSpecifier err t <|> throwsField err t <|> throwsEntry err t
  let [] ← compareIdentity err t | none
  return .single c

end JsProof.Test262.DynamicOption.Fault.Read
