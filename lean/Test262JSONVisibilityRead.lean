import Test262JSONVisibilitySteps

/-! Keep all receiver, flag and callback bindings until each
assertion has been matched. The three parse arguments and expected
flags are independent source literals. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.JSONVisibility
open Values (Text)
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

abbrev lexAll := JSONReviver.lexAll

structure Bindings where
  record : String
  array : String
  nested : String
  flag : String
  fn : String
  field : Text

def Bindings.locals (b : Bindings) := [b.record,b.array,b.nested,b.flag,b.fn]

def Bindings.name (b : Bindings) : Target → String
  | .record => b.record
  | .array => b.array
  | .nested => b.nested

def receiver : Reader String
  | .word "var" :: .word name :: ts => do
    let ts ← consume [.eq,.word "new",.word "Proxy",.lp] ts
    return (name,ts)
  | _ => none

def call (b : Bindings) (target : Target) (ts : Input) : Option (Step × Input) := do
  let .word key :: .comma :: .word v :: .rp :: .lc :: ts ←
    consume [.word b.fn,.eq,.word "function",.lp] ts | none
  guard (BoundInvocation.distinct (key::v::b.locals))
  let (field,ts) ← JSONInspection.condition key ts
  guard (field = b.field)
  let ts ← consume [.lc,.word b.flag,.eq,.word "true",.semi,.rc] ts
  let (slot,ts) ← JSONTrap.assignment (b.name target) ts
  let ts ← consume [.semi,.word "return",.word v,.semi,.rc,.semi,
    .word b.flag,.eq,.word "false",.semi] ts
  let .str input :: ts ← consume [.word "JSON",.dot,.word "parse",.lp] ts | none
  let .word expected :: ts ← consume [.comma,.word b.fn,.rp,.semi,.word "assert",.dot,
    .word "sameValue",.lp,.word b.flag,.comma] ts | none
  guard (expected = "true" ∨ expected = "false")
  return (⟨target,slot,input,decide (expected = "true")⟩,← finish ts)

def parse (tokens : Runtime.Tokens) : Option Program := do
  let (record,ts) ← receiver (← JSONReviver.separated tokens)
  let (length,.comma :: .word field :: .colon :: ts) ←
    JSONDirect.literal (← consume [.lc,.word "length",.colon] ts) | none
  guard (JSONMember.propertyName field)
  guard (field ≠ "__proto__" ∧ field ≠ "length")
  let (value,ts) ← JSONDirect.literal ts
  let (array,ts) ← receiver (← consume [.rc,.comma,.lc,.rc,.rp,.semi] ts)
  let (nested,ts) ← receiver (← consume [.lb,.rb,.comma,.lc,.rc,.rp,.semi] ts)
  let .word flag :: .comma :: .word fn :: .semi :: ts ←
    consume [.word array,.comma,.lc,.rc,.rp,.semi,.word "var"] ts | none
  let b : Bindings := ⟨record,array,nested,flag,fn,(bytes field).map Char.toNat⟩
  guard (BoundInvocation.distinct b.locals)
  let (item,.semi :: ts) ← JSONDirect.literal
    (← consume [.word array,.dot,.word field,.eq] ts) | none
  let (first,ts) ← call b .record ts
  let (second,ts) ← call b .array ts
  let (third,[]) ← call b .nested ts | none
  return ⟨b.field,length,value,item,[first,second,third]⟩

end JsProof.Test262.JSONVisibility
