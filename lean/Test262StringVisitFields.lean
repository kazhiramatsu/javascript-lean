import Test262StringVisitRun

/-! Only toString and valueOf are assigned, once each. A flag must
have been declared as a writable variable before its closure. Local
constructor and receiver names cannot shadow a flag or an intrinsic. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringVisit.Parser
open Objects
open TypedArrayBrands (Reader Tokens)
open StringSplitOrder.Parser (safe)

def variables (used : List String) : Nat → Reader (List String)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let .word kw :: .word name :: .gt :: .word "false" :: .semi :: rest := ts
      | return (used.reverse,ts)
    guard ((kw = "var" ∨ kw = "let") ∧ safe name used)
    variables (name :: used) n rest

def declaration (used : List String) : Reader String
  | .word kw :: .word name :: .gt :: rest => do
    guard ((kw = "let" ∨ kw = "const" ∨ kw = "var") ∧ safe name used)
    return (name,rest)
  | _ => none

def key : String → Option Key
  | "toString" => some Conversion.toStringKey
  | "valueOf" => some Conversion.valueOfKey
  | _ => none

def closure (names : List String) : Reader Closure
  | .lp :: .rp :: .lc :: .word name :: .gt :: .word "true" :: .semi :: xs => do
    guard (names.contains name)
    let (body,rest) ← StringSplitOrder.Parser.result xs
    return (⟨name,body⟩,rest)
  | _ => none

def field (names : List String) : Reader Field
  | .word method :: xs => do
    let k ← key method
    let ts := match xs with
      | .colon :: .word "function" :: ts => ts
      | _ => xs
    let (c,rest) ← closure names ts
    return (⟨k,c⟩,rest)
  | _ => none

def nextObject (names : List String) (parent : String) (inherited : Key) (ts : Tokens) :
    Option (Child × Tokens) := do
  let (fn,.word "function" :: .lp :: .rp :: .lc :: .rc :: .semi :: rest) ←
    declaration (parent :: names) ts | none
  let .word target :: .dot :: .word "prototype" :: .gt :: .word base :: .semi :: ts := rest
    | none
  guard (target = fn ∧ base = parent)
  let (child,.word "new" :: .word call :: .lp :: .rp :: .semi :: rest) ←
    declaration (fn :: parent :: names) ts | none
  let .word obj :: .dot :: .word method :: .gt :: .word "function" :: ts := rest | none
  guard (call = fn ∧ obj = child)
  let k ← key method
  guard (k ≠ inherited)
  let (c,.semi :: rest) ← closure names ts | none
  return (⟨fn,child,[⟨k,c⟩]⟩,rest)

def endObject : Tokens → Option Tokens
  | .comma :: .rc :: .semi :: rest | .rc :: .semi :: rest => some rest
  | _ => none

def object (names : List String) (ts : Tokens) : Option (Layout × Tokens) := do
  let (parent,.lc :: xs) ← declaration names ts | none
  let (first,rest) ← field names xs
  if let some tail := endObject rest then
    let (c,more) ← nextObject names parent first.key tail
    return (⟨names,parent,[first],some c⟩,more)
  let .comma :: xs := rest | none
  let (second,rest) ← field names xs
  guard (second.key ≠ first.key)
  return (⟨names,parent,[first,second],none⟩,← endObject rest)

end JsProof.Test262.StringVisit.Parser
