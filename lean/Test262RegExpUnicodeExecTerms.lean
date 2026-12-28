import Test262RegExpUnicodeExecRun

/-! Scalar, array and nested string observations. A named subject
can occur as a later expected value only at its own binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpUnicodeExec.Parser
open Values (Text Datum)
open TypedArrayBrands (Reader Tokens)
open RegExpWord.Parser (fresh)
open RegExpParts.Parser (fixed)
open RegExpItems.Parser (field)
open BigIntMethod.Parser (close)

abbrev Binding := Option (String × Text)

def used (rx : String) : Binding → List String
  | none => rx :: fixed
  | some (s,_) => s :: rx :: fixed

def declare (rx : String) : Reader Binding
  | .word "var" :: .word name :: .gt :: .text s :: .semi :: xs => do
    guard (fresh (rx :: fixed) name)
    return (some (name,s),xs)
  | xs => some (none,xs)

def subject (b : Binding) : Reader Text
  | .text s :: xs => some (s,xs)
  | .word name :: xs => do
    let (ref,s) ← b
    guard (ref = name)
    return (s,xs)
  | _ => none

def method (b : Binding) : Reader Text
  | .dot :: .word "exec" :: .lp :: xs => do
    let (s,.rp :: tail) ← subject b xs | none
    return (s,tail)
  | _ => none

def expected (b : Binding) (ts : Tokens) : Option (Datum × Tokens) := do
  if let some (d,xs) := BoxedMethod.Parser.literal ts then return (d,xs)
  let (s,tail) ← subject b ts
  return (.text s,tail)

def named (rx : Option String) (b : Binding) (result : Option String) : Reader Goal
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word id :: xs => do
    if rx = some id then
      let .dot :: .word "lastIndex" :: .comma :: xs := xs | none
      let (d,tail) ← expected b xs
      return (.offset d,← close none tail)
    guard (result = some id)
    match xs with
    | .comma :: .word "null" :: tail => return (.miss,← close none tail)
    | _ =>
      let (k,rest) ← field xs
      match rest with
      | .comma :: xs =>
        let (d,tail) ← expected b xs
        return (.array (.value k d),← close none tail)
      | _ =>
        let (key,.comma :: xs) ← field rest | none
        let (d,tail) ← expected b xs
        return (.text k key d,← close none tail)
  | _ => none

def goal (rx : Option String) (b : Binding) (result : Option String)
    (ts : Tokens) : Option (Goal × Tokens) := do
  if let some g := named rx b result ts then return g
  let out ← result
  let (g,tail) ← RegExpItems.Parser.goal out ts
  return (.array g,tail)

def goals (rx : Option String) (b : Binding) (result : Option String) :
    Nat → Tokens → Option (List Goal)
  | _,[] => some []
  | fuel+1,ts => do
    let (g,tail) ← goal rx b result ts
    return g :: (← goals rx b result fuel tail)
  | _,_ => none

def all (rx : Option String) (b : Binding) (result : Option String)
    (ts : Tokens) : Option (List Goal) := do
  let (g,tail) ← goal rx b result ts
  return g :: (← goals rx b result tail.length tail)

end JsProof.Test262.RegExpUnicodeExec.Parser
