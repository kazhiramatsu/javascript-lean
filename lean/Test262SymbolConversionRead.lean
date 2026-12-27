import Test262SymbolConversionRun

/-! Only the declared log can be changed by a method. All references
to the tested object must use the second declaration. Every invocation
is followed by a check of the resulting log, including exceptional paths. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.SymbolConversion
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close blockEnd)
open PrimitivePair (End Method Pair)

def terminal : Reader End
  | .rc :: rest => some (.value .undef,rest)
  | .word "return" :: .lc :: .rc :: xs => do
    return (.object,← blockEnd xs)
  | .word "return" :: xs => do
    let (d,tail) ← BigIntConversion.Parser.literal xs
    return (.value d,← blockEnd tail)
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp :: xs => do
    return (.harness,← blockEnd xs)
  | _ => none

def method (log : String) : Reader (Option Method)
  | .word "null" :: rest => some (none,rest)
  | .word "function" :: .lp :: .rp :: .lc :: .word target :: .word "+=" ::
    .text marker :: .semi :: xs => do
    guard (target = log)
    let (e,rest) ← terminal xs
    return (some ⟨marker,e⟩,rest)
  | _ => none

def pair (log : String) : Reader Pair
  | .lc :: .word "toString" :: .colon :: xs => do
    let (a,.comma :: .word "valueOf" :: .colon :: xs) ← method log xs | none
    let (b,tail) ← method log xs
    match tail with
    | .rc :: rest | .comma :: .rc :: rest => return (⟨a,b⟩,rest)
    | _ => none
  | _ => none

def invoke (obj : String) : Tokens → Option Tokens
  | .word "Symbol" :: .lp :: .word subject :: .rp :: xs =>
    if subject = obj then some xs else none
  | _ => none

def observation (obj : String) : Reader Expected
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word expected :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: xs => do
    guard (expected = "Test262Error" ∨ expected = "TypeError")
    let rest ← close none (← blockEnd (← invoke obj xs))
    return (if expected = "TypeError" then .typeError else .harness,rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let .dot :: .word "description" :: .comma :: ys ← invoke obj xs | none
    let (d,rest) ← BigIntConversion.Parser.literal ys
    return (.description d,← close none rest)
  | xs => do
    let .semi :: rest ← invoke obj xs | none
    return (.normal,rest)

def next (log obj : String) : Reader Block
  | .word target :: .gt :: xs => do
    guard (target = obj)
    let (data,.semi :: .word name :: .gt :: .text initial :: .semi :: tail) ← pair log xs | none
    guard (name = log)
    let (e,.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word observed ::
      .comma :: .text text :: rest) ← observation obj tail | none
    guard (observed = log)
    return (⟨data,initial,e,text⟩,← close none rest)
  | _ => none

def blocks (log obj : String) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (b,rest) ← next log obj xs
    return b :: (← blocks log obj n rest)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let .word kind :: .word log :: .comma :: .word obj :: .semi :: xs :=
    BigIntMethod.kinds false ts | none
  guard ((kind = "var" ∨ kind = "let") ∧ Realm.scriptIdentifier log ∧
    Realm.scriptIdentifier obj ∧ log ≠ obj)
  Parser.blocks log obj xs.length xs

end JsProof.Test262.SymbolConversion
