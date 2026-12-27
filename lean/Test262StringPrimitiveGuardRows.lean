import Test262StringPrimitiveGuardRun
import Test262StringSubstrRows

/-! The two array layouts have no holes or user-defined iterators.
Bindings are fresh and distinct, even when a second value from the
same primitive family appears after an earlier deletion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringPrimitiveGuard.Parser
open TypedArrayBrands (Reader Tokens)
open Values (Datum Text Number)
open StringSubstrReference.Parser (fresh substitute)

structure Input where
  value : Datum
  expected : Option Text
  family : Family

def literal : Reader Datum
  | .word "true" :: xs => some (.flag true,xs)
  | .word "false" :: xs => some (.flag false,xs)
  | .bigint n :: xs => some (.big n,xs)
  | .sign true :: .bigint n :: xs => some (.big (-n),xs)
  | .decimal n :: xs => if n < 10^20 then some (.number (Number.ofNat n),xs) else none
  | .sign true :: .decimal n :: xs =>
    if n < 10^20 then some (.number (Number.ofNat n).negate,xs) else none
  | _ => none

def family : String → Option Family
  | "Boolean" => some .boolean
  | "Number" => some .number
  | "BigInt" => some .bigint
  | _ => none

def pair : Reader (Option Text)
  | .text s :: .comma :: rest => some (some s,rest)
  | rest => some (none,rest)

def input : Reader Input
  | .lb :: ts => do
    let (value,.comma :: xs) ← literal ts | none
    let (expected,.word kind :: .dot :: .word "prototype" :: .rb :: rest) ← pair xs | none
    let f ← family kind
    guard (f.accepts value)
    return (⟨value,expected,f⟩,rest)
  | _ => none

def inputs : Nat → Reader (List Input)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .rb :: rest := ts then return ([],rest)
    let (item,rest) ← input ts
    match rest with
    | .comma :: more =>
      let (others,last) ← inputs n more
      return (item :: others,last)
    | .rb :: more => return ([item],more)
    | _ => none

structure Bindings where
  name : String
  expected : Option String
  proto : String

def header (table : String) : Reader Bindings
  | .word "for" :: .lp :: .word "const" :: .lb :: .word first :: .comma :: .word second ::
      .rb :: .word "of" :: .word used :: .rp :: .lc :: ts => do
    guard (table = used ∧ fresh [table] first ∧ fresh [first,table] second)
    return (⟨first,none,second⟩,ts)
  | .word "for" :: .lp :: .word "const" :: .lb :: .word first :: .comma :: .word second ::
      .comma :: .word third :: .rb :: .word "of" :: .word used :: .rp :: .lc :: ts => do
    guard (table = used ∧ fresh [table] first ∧ fresh [first,table] second ∧
      fresh [second,first,table] third)
    return (⟨first,some second,third⟩,ts)
  | _ => none

def template (name : String) (body : Text) : Option Template := do
  let (before,after) ← substitute ("typeof " ++ name) body
  guard (!after.contains 36)
  return ⟨before,after⟩

def row (names : Bindings) (word : String) (item : Input) : Option Row := do
  match names.expected,item.expected with
  | none,none =>
    guard (word = "true" ∨ word = "false")
    return ⟨item.value,.flag (decide (word = "true")),item.family⟩
  | some expected,some units =>
    guard (word = expected)
    return ⟨item.value,.text units,item.family⟩
  | _,_ => none

end JsProof.Test262.StringPrimitiveGuard.Parser
