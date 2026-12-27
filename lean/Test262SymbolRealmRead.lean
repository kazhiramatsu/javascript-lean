import Test262SymbolRealmRun

/-! Read the allocation and global binding before any assertion. Both
member expressions must use their own syntactically bound constructor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.SymbolRealm
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)

abbrev lexAll := DataViewNumericScan.lexAll

def setup : Reader String
  | .word "var" :: .word idn :: .gt :: .word "$262" :: .dot :: .word "createRealm" ::
    .lp :: .rp :: .dot :: .word "global" :: .dot :: .word "Symbol" :: .semi :: xs => do
    guard (Realm.scriptIdentifier idn)
    return (idn,xs)
  | _ => none

def member : Reader Member
  | .dot :: .word "for" :: xs => some (.method .intern,xs)
  | .dot :: .word "keyFor" :: xs => some (.method .keyFor,xs)
  | .dot :: .word name :: xs => do
    let tag ← Symbols.lookup name
    guard (tag.name = name)
    return (.constant tag,xs)
  | xs => some (.ctor,xs)

def equality : String → Option Bool
  | "sameValue" => some true
  | "notSameValue" => some false
  | _ => none

def assertion (other : String) : Reader Statement
  | .word "assert" :: .dot :: .word kind :: .lp :: .word "Symbol" :: xs => do
    let eq ← equality kind
    let (left,.comma :: .word name :: xs) ← member xs | none
    guard (name = other)
    let (right,tail) ← member xs
    return (⟨left,right,eq⟩,← close none tail)
  | _ => none

def assertions (other : String) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (next,tail) ← assertion other xs
    return next :: (← assertions other n tail)

def parse (ts : Lex.Tokens) : Option Program := do
  let (name,xs) ← setup (ts.map (·.kind))
  let (first,tail) ← assertion name xs
  return first :: (← assertions name tail.length tail)

end JsProof.Test262.SymbolRealm
