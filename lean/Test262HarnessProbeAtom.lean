import Test262HarnessProbeRun

/-!
The key used for definition and both arguments of the helper are
checked together. A fresh Symbol binding is distinct from its description.
The numeric grammar is bounded to exact nonnegative integers.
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

def logical : Read Bool
  | ⟨.word "true",_⟩::ts => some (true,ts)
  | ⟨.word "false",_⟩::ts => some (false,ts)
  | _ => none

def small (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← numberToken ts
  guard (n ≤ 999)
  return (n,ts)

def readAttribute : Read Attribute
  | ⟨.word "enumerable",_⟩::ts => some (.enumerable,ts)
  | ⟨.word "configurable",_⟩::ts => some (.configurable,ts)
  | ⟨.word "writable",_⟩::ts => some (.writable,ts)
  | _ => none

def setting (ts : Tokens) : Option (Setting × Tokens) := do
  let (a,ts) ← readAttribute (← take [.lc] ts)
  let (b,ts) ← logical (← take [.colon] ts)
  if let some rest := take [.comma,.word "value",.colon] ts then
    let (n,rest) ← small rest
    return (⟨a,b,some n⟩,← take [.rc] rest)
  return (⟨a,b,none⟩,← take [.rc] ts)

def defineTokens : List Lexeme := [.word "Object",.dot,.word "defineProperty",.lp]

def arguments : Base → List Lexeme
  | .localObject true _ => [.word "obj",.comma,.word "s"]
  | .localObject false _ => [.word "obj",.comma,.str (ascii "a")]
  | .globalObject _ => [.word "this",.comma,.str (ascii "Object")]
  | .array _ => [.word "array",.comma,.str (ascii "length")]

def target (ts : Tokens) : Option (Base × Tokens) := do
  if let some rest := take (defineTokens ++ arguments (.globalObject true)) ts then
    let (b,rest) ← logical (← take [.comma,.lc,.word "configurable",.colon] rest)
    let rest ← take [.comma,.word "value",.colon,.word "Object",.rc,.rp,.semi] rest
    return (.globalObject b,rest)
  if let some rest := take [.word "var",.word "array",.eq,.lb] ts then
    let (x,rest) ← small rest
    let (y,rest) ← small (← take [.comma] rest)
    let (z,rest) ← small (← take [.comma] rest)
    return (.array [x,y,z],← take [.rb,.semi] rest)
  let ts ← take [.word "var",.word "obj",.eq,.lc,.rc,.semi] ts
  let sym := take [.word "var",.word "s",.eq,.word "Symbol",.lp,.str (ascii "1"),.rp,.semi] ts
  let arg := if sym.isSome then Lexeme.word "s" else Lexeme.str (ascii "a")
  let ts ← take (defineTokens ++ [.word "obj",.comma,arg,.comma]) (sym.getD ts)
  let (d,ts) ← setting ts
  return (.localObject sym.isSome d,← take [.rp,.semi] ts)

def helper : Read (Attribute × Bool)
  | ⟨.word "verifyWritable",_⟩::ts => some ((.writable,true),ts)
  | ⟨.word "verifyNotWritable",_⟩::ts => some ((.writable,false),ts)
  | ⟨.word "verifyEnumerable",_⟩::ts => some ((.enumerable,true),ts)
  | ⟨.word "verifyNotEnumerable",_⟩::ts => some ((.enumerable,false),ts)
  | ⟨.word "verifyConfigurable",_⟩::ts => some ((.configurable,true),ts)
  | ⟨.word "verifyNotConfigurable",_⟩::ts => some ((.configurable,false),ts)
  | _ => none

end JsProof.Test262.HarnessProbe
