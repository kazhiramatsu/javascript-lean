import Test262HarnessProbeAtom

/-!
Require both guards around a negative case. Failing the constructor
test or leaving the flag false reaches an unconditional throw. The
checks on direct calls name the same property as the trial.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessProbe
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (lex Read)

def throwStart (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "new"] (← tight (← take [.word "throw"] ts))
  if let some rest := take [.word "Error",.lp] ts then return rest
  take [.word "Test262Error",.lp] ts

def throwEnd (ts : Tokens) : Option Tokens := do
  let (_,ts) ← textToken (← throwStart ts)
  take [.rp,.semi,.rc] ts

def catchStart (ts : Tokens) : Option Tokens := do
  let ts ← take [.rc,.word "catch",.lp,.word "err",.rp,.lc,
    .word "threw",.eq,.word "true",.semi,.word "if",.lp,.word "err",.dot,
    .word "constructor",.word "#neq",.word "Test262Error",.rp,.lc] ts
  let (_,ts) ← textToken (← throwStart ts)
  let ts ← take [.plus,.word "err",.dot,.word "constructor",.dot,.word "name",.plus] ts
  let (_,ts) ← textToken ts
  take [.rp,.semi,.rc] ts

def catchEnd (ts : Tokens) : Option Tokens := do
  let ts ← take [.rc,.word "if",.lp,.word "threw",.same,.word "false",.rp,.lc] ts
  throwEnd ts

def finish (b : Base) (ts : Tokens) : Option Ending := do
  match b with
  | .globalObject _ =>
    guard ts.isEmpty
    return .done
  | .array _ =>
    let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word "array",.dot,
      .word "length",.comma] ts
    let (n,ts) ← small ts
    let (_,ts) ← textToken (← take [.comma] ts)
    let [] ← take [.rp,.semi] ts | none
    return .read n
  | .localObject false _ =>
    let ts ← take [.word "if",.lp,.word "obj",.dot,.word "a",.word "#neq"] ts
    let (n,ts) ← small ts
    let [] ← throwEnd (← take [.rp,.lc] ts) | none
    return .read n
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let start := take [.word "var",.word "threw",.eq,.word "false",.semi] ts
  let (b,ts) ← target (start.getD ts)
  let ts ← if start.isSome then take [.word "try",.lc] ts else some ts
  let ((a,e),ts) ← helper ts
  let ts ← take ([.lp] ++ arguments b ++ [.rp,.semi]) ts
  if start.isSome then
    let [] ← catchEnd (← catchStart ts) | none
    return ⟨b,a,e,.caught⟩
  return ⟨b,a,e,← finish b ts⟩

end JsProof.Test262.HarnessProbe
