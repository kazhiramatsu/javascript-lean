import Test262StringVisitFields

/-! The complete script includes the post-call assertions on flags.
Every read uses the final heap, including after an expected exception. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringVisit
open TypedArrayBrands (Reader Tokens)

namespace Parser
open BigIntMethod.Parser (close)

def assertion (name : String) (ts : Tokens) :
    Option (Objects.Strings.Form × StringScripts.Expected × Tokens) := do
  let env := StringScripts.Parser.Scope.bind {} name false
  let (.invoke id true (.name target) [] expected,rest) ←
    StringScripts.Parser.assertion StringForm.library env ts | none
  guard (target = name)
  let direct : Bool := match expected with | .sameName _ => false | _ => true
  guard direct
  return (← StringForm.library.method id,expected,rest)

def observation : Reader Observation
  | .word "assert" :: .lp :: .word name :: xs => do
    return (⟨name,true⟩,← close none xs)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word name :: .comma :: .word value :: xs => do
    guard (value = "true" ∨ value = "false")
    return (⟨name,decide (value = "true")⟩,← close none xs)
  | _ => none

def observations (names : List String) : Nat → Tokens → Option (List Observation)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (o,tail) ← observation ts
    guard (names.contains o.name)
    return o :: (← observations names n tail)

def run (ts : Tokens) : Option Program := do
  let (names,rest) ← variables [] (ts.length + 1) ts
  let (layout,ts) ← object names rest
  let (m,expected,rest) ← assertion layout.receiver ts
  let visits ← observations names rest.length rest
  guard (!visits.isEmpty)
  return ⟨layout,m,expected,visits⟩

end Parser

abbrev lexAll := DataViewNumericScan.lexAll
def parse (ts : Lex.Tokens) := Parser.run (ts.map Lex.Token.kind)

end JsProof.Test262.StringVisit
