import Test262StringNullMatchRun

/-! The null hook and each direct call agree on the same method.
Compile the returned pattern under empty flags. Every assertion reads
the original object by name and consumes a complete expected value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringNullMatch
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)
open Values (Number)

def result (k : Kind) : Reader Expected := fun ts => do
  match k,ts with
  | .matching,.comma :: .word "null" :: tail => return (.noMatch,← close none tail)
  | .matching,.lb :: .decimal 0 :: .rb :: .comma :: .text s :: tail =>
    return (.entry s,← close none tail)
  | .search,.comma :: .sign true :: .decimal n :: tail =>
    guard (n ≤ 2^53)
    let value := if n = 0 then Number.negZero else Number.ofInt (-Int.ofNat n)
    return (.offset value,← close none tail)
  | .search,.comma :: .decimal n :: tail =>
    guard (n ≤ 2^53)
    return (.offset (.ofNat n),← close none tail)
  | _,_ => none

def action (k : Kind) (name : String) : Reader Action
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .text s ::
      .dot :: .word method :: .lp :: .word arg :: .rp :: xs => do
    guard (arg = name ∧ method = StringEdition.methodName k.method)
    let (expect,rest) ← result k xs
    return (⟨s,expect⟩,rest)
  | _ => none

def read (k : Kind) (name : String) : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | n+1,xs => do
    let (a,tail) ← action k name xs
    return a :: (← read k name n tail)
  | 0,_ => none

def block (k : Kind) (xs : Tokens) : Option Program := do
  let ((name,q),tail) ← StringNullHook.Parser.head k.method.hook xs
  let compiled ← StringSplit.Parser.pattern q
  let actions ← read k name tail.length tail
  guard (!actions.isEmpty)
  return ⟨k,q,compiled,actions⟩

end Parser

def parse (ts : Lex.Tokens) : Option Program :=
  let rest := StringScripts.Parser.kinds false ts
  Parser.block .matching rest <|> Parser.block .search rest

end JsProof.Test262.StringNullMatch
