import Test262HarnessSelfAtom

/-!
A guarded call must consume both failure branches. The reader accepts
the fixed Error constructor and checks the expression shape in each
unreachable branch. Only the diagnostic string contents may vary.
No additional code is allowed following the immediately invoked function.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessSelf
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack)
open TryCatch (World Action Handler fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def errorStart (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.word "throw"] ts)
  take [.word "new",.word "Error",.lp] ts

def rejection (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "if",.lp,.word "err",.dot,.word "constructor",.word "#neq",
    .word "Test262Error",.rp,.lc] ts
  let (_,ts) ← textToken (← errorStart ts)
  let ts ← take [.plus,.word "err",.dot,.word "constructor",.dot,.word "name",.plus] ts
  let (_,ts) ← textToken ts
  take [.rp,.semi,.rc] ts

def postcondition (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "if",.lp] ts
  let ts ← match take [.bang,.word "threw"] ts with
    | some ts => some ts
    | none => take [.word "threw",.same,.word "false"] ts
  let (_,ts) ← textToken (← errorStart (← take [.rp,.lc] ts))
  take [.rp,.semi,.rc] ts

def zeroCheck : List Lexeme :=
  [.word "assert",.dot,.word "notSameValue",.lp,.word "err",.dot,.word "message",
    .dot,.word "indexOf",.lp,.str (ascii "-0"),.rp,.comma,.minus,.number 1,.rp,.semi]

def guardedCall (ts : Tokens) : Option (Statement × Tokens) := do
  let (c,ts) ← call (← take [.word "try",.lc] ts)
  let ts ← take [.rc,.word "catch",.lp,.word "err",.rp,.lc,.word "threw",.eq,
    .word "true",.semi] ts
  let ts ← rejection ts
  let signed := take zeroCheck ts
  let ts ← postcondition (← take [.rc] (signed.getD ts))
  return (.protectedCall signed.isSome c,ts)

def readInit (ts : Tokens) : Option (Effect × Tokens) := do
  if let some ts := take [.word "threw",.eq,.word "false",.semi] ts then
    return (.start,ts)
  if let some ts := take [.word "obj",.semi] ts then return (.bindObj,ts)
  if let some ts := take [.word "intrinsicTypeError",.eq,.word "TypeError",.semi] ts then
    return (.capture,ts)
  if let some ts := take [.word "realmGlobal",.eq,.word "$262",.dot,.word "createRealm",
      .lp,.rp,.dot,.word "global",.semi] ts then return (.realm,ts)
  let ts ← take [.word "asyncFunProto",.eq,.word "Object",.dot,.word "getPrototypeOf",
    .lp,.word "async"] ts
  let ts ← take [.word "function",.lp,.rp,.lc,.rc,.rp,.semi] (← tight ts)
  return (.bindAsync,ts)

def statement (nested : Bool) : Read Statement
  | ⟨.word "var",_⟩::ts => do
    guard (!nested)
    let (x,ts) ← readInit ts
    return (.effect x,ts)
  | ⟨.word "threw",_⟩::ts => do
    return (.effect .reset,← take [.eq,.word "false",.semi] ts)
  | ⟨.word "obj",_⟩::ts => do
    return (.effect .setObj,← take [.eq,.lc,.rc,.semi] ts)
  | ⟨.word "function",_⟩::ts => do
    guard (!nested)
    return (.effect .custom,← take [.word "MyError",.lp,.rp,.lc,.rc] ts)
  | ⟨.word "try",b⟩::ts => guardedCall (⟨.word "try",b⟩::ts)
  | ts => do
    let (c,ts) ← call ts
    return (.direct c,ts)

def statements (nested : Bool) : Nat → Read (List Statement)
  | 0,_ => none
  | _+1,[] => some ([],[])
  | fuel+1,t::ts => do
    if t.lexeme = (if nested then .rc else .lp) then return ([],t::ts)
    let (x,ts) ← statement nested (t::ts)
    let (rest,ts) ← statements nested fuel ts
    return (x::rest,ts)

def parse (ts : Tokens) : Option Program := do
  let (top,ts) ← statements false 32 ts
  if ts.isEmpty then return ⟨top,none⟩
  let ts ← take [.lp,.word "function",.lp,.rp,.lc,.word "function",.word "TypeError",
    .lp,.rp,.lc,.rc] ts
  let (cs,ts) ← statements true 32 ts
  let [] ← take [.rc,.rp,.lp,.rp,.semi] ts | none
  return ⟨top,some cs⟩

end JsProof.Test262.HarnessSelf
