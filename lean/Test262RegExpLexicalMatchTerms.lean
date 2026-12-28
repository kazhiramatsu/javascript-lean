import Test262RegExpLexicalMatchRun
import Test262RegExpSetStatements

/-! Quoted patterns and RegExp literals have distinct token kinds.
Local operands refer only to earlier declarations. Decimal index
expressions must denote array keys exactly. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLexicalMatch
open Objects
open RegExpNameScan (Reader Tokens)
open RegExpModifier (Source compile)

def operand (bound : List String) : Reader Operand
  | .text s :: t => some (.constant (.text s),t)
  | .decimal i :: t => do
    guard (i ≤ Arrays.maxLength)
    return (.constant (.number (.ofNat i)),t)
  | .word "null" :: t => some (.constant .null,t)
  | .word "undefined" :: t => some (.constant .undef,t)
  | .word n :: t => do
    guard (bound.contains n)
    return (.variableRef n,t)
  | _ => none

def source : Reader Source
  | .literal s f :: t => some (⟨⟨s,some f⟩,false⟩,t)
  | .word "new" :: .word "RegExp" :: .lp :: .text s :: .rp :: t =>
    some (⟨⟨s,none⟩,true⟩,t)
  | .word "new" :: .word "RegExp" :: .lp :: .text s :: .comma :: .text f :: .rp :: t =>
    some (⟨⟨s,some f⟩,true⟩,t)
  | _ => none

def initValue (bound : List String) : Reader Init
  | .word n :: .dot :: .word "exec" :: .lp :: ts => do
    guard (bound.contains n)
    let (arg,.rp :: tail) ← operand bound ts | none
    return (.exec n arg,tail)
  | ts => do
    if let some (s,t) := source ts then
      guard (compile s.x).isSome
      return (.create s,t)
    let (v,t) ← operand bound ts
    return (.value v,t)

def field : Reader (Option Objects.Key)
  | .lb :: .decimal i :: .rb :: ts => do
    guard (i < Arrays.maxLength)
    return (some (Assign.indexKey i),ts)
  | .dot :: .word "input" :: ts => some (some RegExpUnit.inputKey,ts)
  | .dot :: .word "index" :: ts => some (some RegExpUnit.indexKey,ts)
  | .dot :: .word "length" :: ts => some (some Assign.lengthKey,ts)
  | .dot :: .word "lastIndex" :: ts => some (some RegExpExec.lastKey,ts)
  | ts => some (none,ts)

def assertion (bound : List String) : Reader Observation
  | .word "assert" :: .dot :: .word method :: .lp :: .word n :: ts => do
    guard (method = "sameValue" ∨ method = "notSameValue")
    guard (bound.contains n)
    let (k,.comma :: ts) ← field ts | none
    let (expected,ts) ← operand bound ts
    return (⟨n,k,expected,decide (method = "sameValue")⟩,← RegExpSetSite.finish ts)
  | _ => none

end JsProof.Test262.RegExpLexicalMatch
