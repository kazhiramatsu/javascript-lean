import Test262DescriptorMirrorRun

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DescriptorMirror
open Objects
open DescriptorScripts (localName ordinaryName V)
open DescriptorScripts.Parser (Tokens Reader expr)

-- The source grammar admits the exact unmodified Math.PI property.
-- The decimal input below is checked against its standard binary64 value.
def pi : SearchScripts.Scalar := .decimal false 3141592653589793 (-15)

theorem pi_exact : pi.eval = some (.number (.ofBits 0x400921fb54442d18)) := by decide +kernel

def argument : Reader Term
  | .word "Math" :: .dot :: .word "PI" :: rest => some (.scalar pi,rest)
  | ts => expr ts

def pluralCall : Reader Term
  | .word "Object" :: .dot :: .word "getOwnPropertyDescriptors" :: .lp :: ts => do
    let (term,.rp :: rest) ← argument ts | none
    return (term,rest)
  | _ => none

def subject (ts : Tokens) : Option (Subject × Tokens) := do
  if let some (term,more) := pluralCall ts then
    return (.all term,more)
  let .word name :: more := ts | none
  guard (localName name)
  return (.variableName name,more)

def test : Reader Query
  | .text k :: .word "in" :: .word name :: rest => do
    guard (ordinaryName k && localName name)
    return (⟨.variableName name,.contains (.string k)⟩,rest)
  | .word name :: .word "instanceof" :: .word "Object" :: rest => do
    guard (localName name)
    return (⟨.variableName name,.instanceOfObject⟩,rest)
  | _ => none

def predicate : Reader Query
  | .lp :: ts => do
    let (q,.rp :: more) ← test ts | none
    return (q,more)
  | ts => test ts

def inspectCall : Reader Query
  | .word "Object" :: .dot :: .word method :: .lp :: ts => do
    let (base,.rp :: more) ← subject ts | none
    if method == "getPrototypeOf" then return (⟨base,.prototype⟩,more)
    guard (method == "keys" || method == "getOwnPropertySymbols")
    let .dot :: .word "length" :: rest := more | none
    return (⟨base,.count (method == "getOwnPropertySymbols")⟩,rest)
  | ts => predicate ts

def saved : Reader Item
  | .word "var" :: .word x :: .gt :: ts => do
    guard (localName x)
    if let some (term,.semi :: rest) := pluralCall ts then
      return (.save x ⟨.all term,.self⟩,rest)
    let (q,.semi :: rest) ← inspectCall ts | none
    return (.save x q,rest)
  | _ => none

def expected : Reader V
  | .word "Object" :: .dot :: .word "prototype" :: rest =>
    some (.object DescriptorScripts.root,rest)
  | ts => do
    let (d,rest) ← SearchScripts.Parser.scalar ts
    let v ← d.eval
    return (.primitive v,rest)

def close : Tokens → Option Tokens
  | .rp :: .semi :: ts | .comma :: .text _ :: .rp :: .semi :: ts => some ts
  | _ => none

def assertion : Reader Item
  | .word "assert" :: .lp :: ts => do
    let (q,tail) ← predicate ts
    return (.expect q (DescriptorScripts.boolean true),← close tail)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (q,.comma :: more) ← inspectCall ts | none
    let (v,tail) ← expected more
    return (.expect q v,← close tail)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (term,.semi :: .rc :: more) ← pluralCall ts | none
    return (.throws term,← close more)
  | _ => none

end JsProof.Test262.DescriptorMirror
