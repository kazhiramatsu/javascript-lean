import Test262AccessorSurfaceRun

/-! Parse a descriptor literal with unordered, non-duplicated fields.
The names used to obtain a descriptor and to probe its holder are
resolved independently and must identify the same intrinsic slot. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.AccessorSurface
open TypedArrayBrands (Reader Tokens)
open SymbolDescriptor.Parser (readFields)
open Assignments (ascii)

abbrev lexAll := SymbolDescriptor.lexAll

def property : Reader Objects.Key
  | .text key :: rest => some (.string key,rest)
  | .word "Symbol" :: .dot :: .word key :: rest => do
    return (.symbol (← Symbols.lookup key).id,rest)
  | _ => none

def owner : Reader (List String)
  | .word root :: .dot :: .word "prototype" :: xs => some ([root,"prototype"],xs)
  | .word root :: xs => some ([root],xs)
  | _ => none

def address (ts : Tokens) : Option (Slot × Tokens) := do
  let (path,.comma :: more) ← owner ts | none
  let (key,rest) ← property more
  return (← lookup path key,rest)

def methodAt (ts : Tokens) : Option (Slot × Tokens) := do
  let (path,.lb :: xs) ← owner ts | none
  let (key,.rb :: rest) ← property xs | none
  let slot ← lookup path key
  guard (!slot.getter)
  return (slot,rest)

def metadataFor (s : Slot) : Tokens → Option Program
  | .comma :: .text field :: .comma :: .lc :: ts => do
    let d ← readFields 4 {} ts
    let f ← if field == ascii "name" then some Field.name
      else if field == ascii "length" then some Field.length else none
    return .metadata s f (← d.value) (← d.writable) (← d.enumerable) (← d.configurable)
  | _ => none

def before (x : String) : Reader (SymbolDescriptor.Field × Values.Datum)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (k,more) ← SymbolDescriptor.Parser.item x ts
    let (v,rest) ← BigIntConversion.Parser.literal more
    return ((k,v),← BigIntMethod.Parser.close none rest)
  | _ => none

def closed (expected : Slot) (ts : Tokens) : Option Tokens := do
  let (s,.rp :: .semi :: tail) ← address ts | none
  guard (s = expected)
  return tail

def writeProbe (expected : Slot) : Reader Bool
  | .word "verifyNotWritable" :: .lp :: ts => do
    let (s,.comma :: more) ← address ts | none
    let (key,.rp :: .semi :: tail) ← property more | none
    guard (s = expected ∧ s.species = true ∧ key = s.key)
    return (true,tail)
  | ts => some (false,ts)

def attributes (s : Slot) : Tokens → Option (Bool × Bool × Bool)
  | .word "verifyProperty" :: .lp :: ts => do
    let (target,.comma :: .lc :: more) ← address ts | none
    guard (target = s)
    let d ← readFields 4 {} more
    guard (d.writable.isNone && d.value.isNone)
    return (false,← d.enumerable,← d.configurable)
  | ts => do
    let (write,.word "verifyNotEnumerable" :: .lp :: more) ← writeProbe s ts | none
    let .word "verifyConfigurable" :: .lp :: rest ← closed s more | none
    let [] ← closed s rest | none
    return (write,false,true)

end JsProof.Test262.AccessorSurface
