import Test262JSONRawShapeRun

/-! One explicitly declared helper and all of its direct calls.
Observe prototype, presence, dense name and symbol lists and the
returned string. No expected list is supplied by the test path. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONRawShape
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open Values (Text)

abbrev lexAll := JSONRaw.lexAll

def array (arg method : String) (ts : Input) : Option (List Text × Input) := do
  let ts ← consume [.word "assert",.dot,.word "compareArray",.lp,
    .word "Object",.dot,.word method,.lp,.word arg,.rp,.comma,.lb] ts
  let (names,ts) ← JSONRaw.strings 65 ts
  return (names,← finish ts)

def observer (arg result : String) (ts : Input) : Option (Observer × Input) := do
  let ts ← consume [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,
    .word "getPrototypeOf",.lp,.word arg,.rp,.comma,.word "null"] ts
  let .str own :: .rp :: ts ← consume [.word "assert",.lp,.word "Object",.dot,
    .word "hasOwn",.lp,.word arg,.comma] (← finish ts) | none
  let (names,ts) ← array arg "getOwnPropertyNames" (← finish ts)
  let (symbols,ts) ← array arg "getOwnPropertySymbols" ts
  let ts ← consume [.word "assert",.dot,.word "sameValue",.lp,.word arg] ts
  let (.string key,ts) ← JSONMember.field ts | none
  let ts ← consume [.comma,.word result] ts
  let .rc :: tail ← finish ts | none
  return (⟨own,names,symbols,key⟩,tail)

def header : Reader (String × Observer)
  | .word "function" :: .word fn :: .lp :: .word arg :: .comma :: .word result ::
      .rp :: .lc :: ts => do
    guard (BoundInvocation.distinct [fn,arg,result])
    let (o,ts) ← observer arg result ts
    return ((fn,o),ts)
  | _ => none

def casesOf (fn : String) : Nat → Input → Option (List Example)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,.word called :: .lp :: ts => do
    guard (fn = called)
    let (input,.comma :: .str expected :: .rp :: .semi :: ts) ← JSONRaw.call ts | none
    return ⟨input,expected⟩ :: (← casesOf fn n ts)
  | _+1,_ => none

def parse (ts : Runtime.Tokens) : Option Program := do
  let ((fn,o),tail) ← header (← JSONRaw.separated ts)
  guard (!tail.isEmpty)
  return ⟨o,← casesOf fn 129 tail⟩

end JsProof.Test262.JSONRawShape
