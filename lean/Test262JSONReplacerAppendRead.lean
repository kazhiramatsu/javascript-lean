import Test262JSONReplacerAppendRun

/-! The toJSON method returns a closed literal. On the replacer side
the guard and compound assignment must read the same named key on
the value parameter. Empty variable bindings and aliases are rejected. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.JSONReplacerAppend
open Values (Text)
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open JSONWrapper (same close)
open JSONHookArguments (literal)

abbrev lexAll := JSONReviver.lexAll

def replacement (v : String) : Reader (Option String × Text)
  | .word "return" :: .word value :: .plus :: .str text :: .semi :: .rc :: ts => do
    guard (value == v)
    return ((none,text),ts)
  | .word "if" :: .lp :: .word x :: .both :: .word y :: .dot :: .word k :: ts => do
    guard (x == v && y == v && JSONMember.propertyName k)
    let .str text :: ts ← consume [.rp,.lc,.word v,.dot,.word k,.addEq] ts | none
    let rest ← consume [.semi,.rc,.word "return",.word v,.semi,.rc] ts
    return ((some k,text),rest)
  | _ => none

def row (ts : Input) : Option (Row × Input) := do
  let ts ← consume [.word "JSON",.dot,.word "stringify",.lp,.lc,.word "toJSON",.colon,
    .word "function",.lp,.rp,.lc,.word "return"] (← same ts)
  let (expr,.semi :: .rc :: ts) ← literal [] ts | none
  let .word a :: .comma :: .word v :: .rp :: .lc :: ts ←
    consume [.comma,.word "function",.lp] (← close ts) | none
  guard (BoundInvocation.distinct [a,v])
  let ((key,text),.rp :: .comma :: .str expected :: ts) ← replacement v ts | none
  return (⟨expr,key,text,expected⟩,← finish ts)

def rows : Nat → Input → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,ts) ← row ts
    return q :: (← rows n ts)

def parse (ts : Runtime.Tokens) : Option Program := do
  let p ← rows 32 (← JSONReviver.separated ts)
  guard (!p.isEmpty)
  return p

end JsProof.Test262.JSONReplacerAppend
