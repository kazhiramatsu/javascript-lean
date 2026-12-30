import Test262HarnessProxyRun

/-!
Consume every function and every probe, including both unreachable throw expressions in protected helper branches.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessProxy
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open HarnessSelf (equal same_iff)
open ResourceStack (gate)

namespace Decode

def trap (s : Text) : List (String × String) → Option String
  | [] => none
  | (k,_)::xs => if ascii k = s then some k else trap s xs

def fields : Nat → Tokens → Option (List String × Tokens)
  | _,⟨.rc,_⟩::ts => some ([],ts)
  | n+1,⟨.word key,_⟩::ts => do
    guard (trap (ascii key) catalog = some key)
    let t ← take [.colon,.word "function",.lp,.rp,.lc,.rc,.comma] ts
    let (tail,t) ← fields n t
    guard (!tail.contains key)
    pure (key::tail,t)
  | _,_ => none

def errorBranch (ts : Tokens) : Option Tokens := do
  let t ← tight (← take [.lc,.word "throw"] ts)
  let (_,t) ← textToken (← take [.word "new",.word "Test262Error",.lp] t)
  let (_,t) ← textToken (← take [.plus,.word "trap",.plus] t)
  take [.rp,.semi,.rc] t

def signature (f : String) (ts : Tokens) : Option Tokens := do
  errorBranch (← take [.word "function",.word f,.lp,.word "trap",.rp,.lc,.word "if",.lp,
    .word "typeof",.word "traps",.lb,.word "trap",.rb,.word "#neq",.str (ascii "function"),.rp] ts)

def beginProbe (x : String) := take [.word "var",.word x,.eq,.word "false",.semi,
  .word "try",.lc,.word "traps",.lb,.word "trap",.rb,.lp,.rp,.semi]

def endProbe (x : String) (t : Tokens) : Option Tokens := do
  let t ← errorBranch (← take [.rc,.word "if",.lp,.word x,.rp] t)
  take [.rc] t

def catchPart := take [.rc,.word "catch",.lp,.word "e",.rp,.lc]

def throwsDef (ts : Tokens) : Option Tokens := do
  let t ← beginProbe "failedToThrow" (← signature "assertTrapThrows" ts)
  endProbe "failedToThrow" (← catchPart (← take [.word "failedToThrow",.eq,.word "true",.semi] t))

def succeedsDef (t : Tokens) : Option Tokens := do
  let t ← signature "assertTrapSucceeds" t
  let t ← errorBranch (← take [.word "if",.lp,.word "traps",.lb,.word "trap",.rb,.word "#neq",
    .word "overrides",.lb,.word "trap",.rb,.rp] t)
  let t ← catchPart (← beginProbe "threw" t)
  endProbe "threw" (← take [.word "threw",.eq,.word "true",.semi] t)

def checks (hasOverrides : Bool) : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | n+1,⟨.word f,_⟩::ts => do
    guard (f == "assertTrapThrows" || (hasOverrides && f == "assertTrapSucceeds"))
    let (name,t) ← textToken (← take [.lp] ts)
    let k ← trap name catalog
    let tail ← checks hasOverrides n (← take [.rp,.semi] t)
    pure (⟨k,f == "assertTrapSucceeds"⟩::tail)
  | _,_ => none
end Decode

def parse (t : Tokens) : Option Program := do
  let binding : List Lexeme := [.word "var",.word "traps",.eq,.word "allowProxyTraps",.lp]
  if let some t := take [.word "var",.word "overrides",.eq,.lc] t then
    let (overrides,t) ← Decode.fields 14 t
    let t ← take [.word "overrides",.rp,.semi] (← take binding (← take [.semi] t))
    let t ← Decode.throwsDef (← Decode.succeedsDef t)
    return ⟨some overrides,← Decode.checks true 32 t⟩
  let t ← Decode.throwsDef (← take [.rp,.semi] (← take binding t))
  pure ⟨none,← Decode.checks false 32 t⟩

end JsProof.Test262.HarnessProxy
