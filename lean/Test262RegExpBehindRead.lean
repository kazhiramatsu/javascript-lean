import Test262RegExpBehindRun
import Test262RegExpSetStatements

/-! Consume the whole Script. A sliced literal may be saved once,
or used immediately as a receiver. Calls always have a single
fresh regexp argument, with a checked one-capture grammar. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpBehind
open RegExpNameScan (Reader Tokens)
open RegExpSetSite (finish)

abbrev lexAll := RegExpSetScan.lexAll

def base : Reader Base
  | .text s :: .dot :: .word "slice" :: .lp :: .decimal n :: .rp :: ts => do
    guard (n ≤ Objects.ArraySearch.limit)
    return (⟨s,some n⟩,ts)
  | .text s :: ts => some (⟨s,none⟩,ts)
  | _ => none

def declaration : Reader Init
  | .word "var" :: .word id :: .gt :: ts => do
    guard (Realm.scriptIdentifier id)
    let (b,.semi :: rest) ← base ts | none
    return (some (id,b),rest)
  | ts => some (none,ts)

def receiver (q : Init) : Reader Input
  | .word id :: ts => do
    let some (name,_) := q | none
    guard (id = name)
    return (.variableName name,ts)
  | ts => do
    let (b,rest) ← base ts
    return (.literal b,rest)

def expected (same : Bool) : Reader Expected
  | .comma :: .word "null" :: rest => do
    return (if same then .missing else .found,← finish rest)
  | .lb :: .decimal 1 :: .rb :: .comma :: .text s :: rest => do
    guard same
    return (.saved s,← finish rest)
  | _ => none

def row (q : Init) : Reader Row
  | .word "assert" :: .dot :: .word name :: .lp :: ts => do
    guard (name = "sameValue" ∨ name = "notSameValue")
    let (x,.dot :: .word "match" :: .lp :: .literal p f :: .rp :: rest) ← receiver q ts | none
    guard (compile p f).isSome
    let (e,tail) ← expected (decide (name = "sameValue")) rest
    return (⟨x,p,f,e⟩,tail)
  | _ => none

def rows (q : Init) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | n+1,ts => do
    let (c,tail) ← row q ts
    return c :: (← rows q n tail)
  | 0,_ => none

def parse (ts : Tokens) : Option Program := do
  let (q,rest) ← declaration ts
  guard (!rest.isEmpty)
  return ⟨q,← rows q rest.length rest⟩

end JsProof.Test262.RegExpBehind
