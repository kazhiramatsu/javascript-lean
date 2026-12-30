import Test262PromiseDictionaryRecordsRead

/-!
Descriptor assertions on keyed Promise results. Save both settlement records before any propertyHelper action. Only three-argument data checks with explicit flags and no restoration option are accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryProperties
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := PromiseDictionary.lexAll

inductive Holder where
  | result | fulfilled | rejected
  deriving Repr, Lean.ToExpr

structure Request where
  owner : Holder
  field : Text
  expected : PromiseDictionary.Check.Expected
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

structure Program where
  op : PromiseDictionary.Variant
  source : PromiseDictionaryRecords.Source
  tests : List PromiseDictionary.Check.Test
  aliases : Bool
  probes : List Request
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (take)
open PromiseDictionaryRecords.Read (bool finish)

def saved := take [.word "var",.word "fulfilledEntry",.eq,.word "result",.dot,
  .word "fulfilled",.semi,.word "var",.word "rejectedEntry",.eq,.word "result",
  .dot,.word "rejected",.semi]

def target : String → Option Holder
  | "result" => some .result
  | "fulfilledEntry" => some .fulfilled
  | "rejectedEntry" => some .rejected
  | _ => none

def request (ts : Tokens) : Option (Request × Tokens) := do
  let ⟨.word x,_⟩::⟨.comma,_⟩::⟨.str field,_⟩::rest ←
    take [.word "verifyProperty",.lp] ts | none
  let owner ← target x
  let (v,t) ← PromiseDictionary.Check.Read.expected
    (← take [.comma,.lc,.word "value",.colon] rest)
  let (w,t) ← bool (← take [.comma,.word "writable",.colon] t)
  let (e,t) ← bool (← take [.comma,.word "enumerable",.colon] t)
  let (c,t) ← bool (← take [.comma,.word "configurable",.colon] t)
  return (⟨owner,field,v,w,e,c⟩,← take [.rc,.rp,.semi] t)

def requests : Nat → Tokens → Option (List Request)
  | 0,_ => none
  | n+1,ts => do
    if let some [] := finish ts then return []
    let (r,t) ← request ts
    return r :: (← requests n t)

def prototype : PromiseDictionary.Check.Test → Bool
  | .same (.parent _) _ => true
  | _ => false
end Read

def parse (ts : Tokens) : Option Program := do
  let (op,source,t) ← PromiseDictionaryRecords.Read.direct ts
  let t ← PromiseMethod.take [.dot,.word "then",.lp,.word "function",.lp,
    .word "result",.rp,.lc] t
  let (tests,t) ← PromiseDictionary.Check.Read.checks "result" 5 t
  let .same (.parent none) (.scalar .null)::_ := tests | none
  guard (tests.all Read.prototype)
  let saved := Read.saved t
  let reqs ← Read.requests 9 (saved.getD t)
  guard (!reqs.isEmpty)
  return ⟨op,source,tests,saved.isSome,reqs⟩
end JsProof.Test262.PromiseDictionaryProperties
