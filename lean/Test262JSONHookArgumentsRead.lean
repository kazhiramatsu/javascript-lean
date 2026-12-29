import Test262JSONHookArgumentsRun

/-! Only the object binding can occur in the data expressions.
The callback variables never affect control flow and are observed
only after the serialization has completed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONHookArguments
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open JSONWrapper (close same)
open JSONStringValue (Term)
open Values (Text)

abbrev lexAll := JSONReviver.lexAll

def data (names : List String) : Nat → Term → Bool
  | 0,_ => false
  | _+1,.variableRef name => names.contains name
  | _+1,.literal _ => true
  | n+1,.array xs => xs.all fun x => x.all (data names n)
  | n+1,.record xs => xs.all fun pair => data names n pair.2
  | _+1,_ => false

def literal (names : List String) (ts : Input) : Option (Term × Input) := do
  let (term,ts) ← JSONStringify.term 32 ts
  guard (data names 32 term)
  return (term,ts)

structure Names where
  count : String
  recv : String
  key : String
  obj : String

def declarations : Reader Names
  | .word "var" :: .word count :: .eq :: .number 0 :: .semi ::
      .word "var" :: .word recv :: .comma :: .word key :: .semi ::
      .word "var" :: .word obj :: .eq :: .lc :: ts => do
    let .word arg :: ts ← consume [.word "toJSON",.colon,.word "function",.lp] ts | none
    guard (BoundInvocation.distinct [count,recv,key,obj,arg])
    let ts ← consume [.rp,.lc,.word count,.addEq,.number 1,.semi,.word recv,.eq,
      .word "this",.semi,.word key,.eq,.word arg,.semi,.rc] ts
    let .semi :: ts ← close ts | none
    return (⟨count,recv,key,obj⟩,ts)
  | _ => none

def expected : Reader (Option Text)
  | .str s :: ts => some (some s,ts)
  | .word "undefined" :: ts => some (none,ts)
  | _ => none

def rows (names : Names) : Nat → Input → Option (List Row)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let ts ← consume [.word "JSON",.dot,.word "stringify",.lp] (← same ts)
    let (term,.rp :: .comma :: ts) ← literal [names.obj] ts | none
    let (want,ts) ← expected ts
    let .number count :: ts ← consume [.word names.count,.comma] (← same (← finish ts)) | none
    let ts ← consume [.word names.recv,.comma,.word names.obj] (← same (← finish ts))
    let .str key :: ts ← consume [.word names.key,.comma] (← same (← finish ts)) | none
    return ⟨term,want,count,key⟩ :: (← rows names n (← finish ts))

def parse (tokens : Runtime.Tokens) : Option Program := do
  let (names,ts) ← declarations (← JSONReviver.separated tokens)
  let observations ← rows names 65 ts
  guard (!observations.isEmpty)
  return ⟨names.obj,observations⟩

end JsProof.Test262.JSONHookArguments
