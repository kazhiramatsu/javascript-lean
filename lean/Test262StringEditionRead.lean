import Test262StringEditionInputs

/-! Complete Script forms. The operand supplied to each method, the
binding that is observed, Array.from input and every array index are
checked at their use. Coverage of the array assertion helper is recorded
by the diagnostic manifest. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringEdition
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open Objects.Strings.Protocol (Method)
open Values (Datum Text)
open TypedArrayBrands (Tokens)

def replace (result : String) : Tokens → Option (Datum × Observation)
  | [.comma,.text substitution,.rp,.semi,
      .word "assert",.dot,.word "sameValue",.lp,.word actual,.comma,.text expected,.rp,.semi] => do
    guard (actual = result)
    return (.text substitution,.text expected)
  | _ => none

def search (result : String) : Tokens → Option Observation
  | [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word actual,.comma,.decimal i,.rp,.semi] => do
    guard (actual = result ∧ i ≤ 9007199254740991)
    return .index i
  | _ => none

def allMatches (result pattern : String) : Tokens → Option Observation
  | .rp :: .semi :: .word "const" :: .word name :: .gt :: .word "Array" :: .dot ::
    .word "from" :: .lp :: .word actual :: .rp :: .semi :: ts => do
    guard (available name [result,pattern] ∧ actual = result)
    let (xs,n) ← entries name 0 ts.length ts
    return .all xs n
  | _ => none

def single (pattern : String) (v : Datum) : Tokens → Option Test
  | .word "const" :: .word result :: .gt :: .text s :: .dot :: .word op :: .lp ::
    .word actual :: ts => do
    guard (available result [pattern] ∧ actual = pattern)
    match op with
    | "replace" | "replaceAll" =>
      let (extra,want) ← replace result ts
      let m := if op = "replace" then Method.replace else Method.replaceAll
      return ⟨⟨m,s,v,extra⟩,want⟩
    | "search" => return ⟨⟨.search,s,v,.undef⟩,← search result ts⟩
    | "match" =>
      let .rp :: .semi :: rest := ts | none
      let (x,[]) ← entry result none rest | none
      return ⟨⟨.matching,s,v,.undef⟩,.first x⟩
    | "matchAll" => return ⟨⟨.matchAll,s,v,.undef⟩,← allMatches result pattern ts⟩
    | _ => none
  | _ => none

def splits (pattern : String) (v : Datum) : Nat → Tokens → Option (List Test)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,rest) ← split pattern v ts
    return x :: (← splits pattern v n rest)

end Parser

def parse (tokens : Lex.Tokens) : Option Program := do
  let (p,ts) ← Parser.setup (tokens.map (·.kind))
  let ((name,v),tail) ← Parser.bind ts
  if let some x := Parser.single name v tail then return ⟨p,x,[]⟩
  let x :: xs ← Parser.splits name v tail.length tail | none
  return ⟨p,x,xs⟩

end JsProof.Test262.StringEdition
