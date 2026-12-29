import Test262JSONReplacerSwitchRun

/-! The reference value and case results are closed data expressions.
The two switch parameters are read from the exact assertion and test.
An unmatched key must reach an explicit throw. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.JSONReplacerSwitch
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open JSONWrapper (same)
open JSONHookArguments (literal)

abbrev lexAll := JSONReviver.lexAll

def casesList : Nat → Reader (List Arm)
  | 0,_ => none
  | _+1,.rc :: ts => some ([],ts)
  | n+1,.word "case" :: .str key :: .colon :: .word "return" :: ts => do
    let (expr,.semi :: ts) ← literal [] ts | none
    let (xs,rest) ← casesList n ts
    return ((key,expr)::xs,rest)
  | _,_ => none

def parse (tokens : Runtime.Tokens) : Option Program := do
  let .word "var" :: .word obj :: .eq :: ts ← JSONReviver.separated tokens | none
  let (reference,.semi :: .word "var" :: .word replacer :: .eq :: ts) ← literal [] ts | none
  let .word "function" :: .lp :: .word k :: .comma :: .word v :: .rp :: .lc :: ts := ts | none
  guard (BoundInvocation.distinct [obj,replacer] && BoundInvocation.distinct [k,v])
  let ts ← consume [.word v,.comma,.word "null"] (← same ts)
  let ts ← consume [.word "switch",.lp,.word k,.rp,.lc] (← finish ts)
  let (arms,ts) ← casesList 129 ts
  let ts ← consume [.word "throw",.word "new",.word "Test262Error",.lp] ts
  let ts := match ts with
    | .str _ :: tail => tail
    | tail => tail
  let ts ← same (← consume [.rp,.semi,.rc,.semi] ts)
  let ts ← consume [.word "JSON",.dot,.word "stringify",.lp,.word "null",.comma,
    .word replacer,.rp,.comma,.word "JSON",.dot,.word "stringify",.lp,.word obj,.rp] ts
  guard (← finish ts).isEmpty
  return ⟨reference,arms⟩

end JsProof.Test262.JSONReplacerSwitch
