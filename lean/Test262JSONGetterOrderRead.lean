import Test262JSONGetterOrderRun

/-! Closed property-order and replacer-list scripts. The symbol and
computed access forms outside the ordinary string-key grammar are
rejected. The assigned variable in each getter must be its capture. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.JSONGetterOrder
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open GeneratorMeta (ascii)
open Values (Text)
open JSONDirect (Literal literal)

abbrev lexAll := JSONDirect.lexAll

def data : Nat → Reader (List (Text × Literal))
  | 0,_ => none
  | _+1,.rc :: ts => some ([],ts)
  | n+1,ts => do
    let (key,.colon :: rest) ← JSONStringify.label ts | none
    guard (key != ascii "__proto__")
    let (v,left) ← literal rest
    match left with
    | .rc :: tail => return ([(key,v)],tail)
    | .comma :: tail =>
      let (values,ts) ← data n tail
      return ((key,v)::values,ts)
    | _ => none

def target (name : String) : Reader Text
  | .word owner :: rest => do
    guard (name = owner)
    let (.string key,ts) ← JSONMember.field rest | none
    guard (key != ascii "__proto__")
    return (key,ts)
  | _ => none

def assign (name : String) (ts : Input) : Option ((Text × Literal) × Input) := do
  let (k,.eq :: rest) ← target name ts | none
  let (x,.semi :: rest) ← literal rest | none
  return ((k,x),rest)

def changes (name : String) : Nat → Reader (List Edit)
  | 0,_ => none
  | _+1,.word "var" :: ts => some ([],.word "var" :: ts)
  | n+1,.word "delete" :: ts => do
    let (key,.semi :: rest) ← target name ts | none
    let (edits,tail) ← changes name n rest
    return (.erase key::edits,tail)
  | n+1,ts => do
    let ((key,x),rest) ← assign name ts
    let (edits,tail) ← changes name n rest
    return (.write key x::edits,tail)

def endGetter : Input → Option Input
  | .rc :: .semi :: ts | .comma :: .rc :: .semi :: ts => some ts
  | _ => none

def keys : Reader (Option (List Text))
  | .rp :: rest => some (none,rest)
  | .comma :: .lb :: ts => do
    let (names,.rp :: ts) ← JSONReviver.names 257 ts | none
    return (some names,ts)
  | _ => none

def counted (count : String) (ts : Input) : Option Program := do
  let .word "var" :: .word obj :: ts := ts | none
  guard (BoundInvocation.distinct [count,obj])
  let ts ← consume [.eq,.lc,.word "get"] ts
  let (key,ts) ← JSONStringify.label ts
  let ts ← consume [.lp,.rp,.lc,.word count,.addEq,.number 1,.semi,.word "return"] ts
  let (value,.semi :: .rc :: ts) ← literal ts | none
  let ts ← endGetter ts
  let ts ← consume [.word "assert",.dot,.word "sameValue",.lp,.word "JSON",.dot,
    .word "stringify",.lp,.word obj] ts
  let (list,.comma :: .str expected :: ts) ← keys ts | none
  let .number n :: ts ← consume [.word "assert",.dot,.word "sameValue",.lp,
    .word count,.comma] (← finish ts) | none
  guard (← finish ts).isEmpty
  return ⟨[],key,.literal,.increment,value,[],list,expected,some n⟩

def ordered (obj : String) (ts : Input) : Option Program := do
  let (fields,ts) ← data 257 ts
  let .str key :: ts ← consume [.semi,.word "Object",.dot,.word "defineProperty",
    .lp,.word obj,.comma] ts | none
  let .word e :: ts ← consume [.comma,.lc,.word "enumerable",.colon] ts | none
  guard (e = "true" ∨ e = "false")
  let ts ← consume [.comma,.word "get",.colon,.word "function",.lp,.rp,.lc] ts
  let ((targetKey,x),.word "return" :: ts) ← assign obj ts | none
  let (value,.semi :: .rc :: .rc :: .rp :: .semi :: ts) ← literal ts | none
  let (updates,.word "var" :: .word actual :: ts) ← changes obj 257 ts | none
  let ts ← consume [.eq,.word "JSON",.dot,.word "stringify",.lp,.word obj] ts
  let (list,.semi :: .word "var" :: .word want :: .eq :: .str expected :: ts) ← keys ts | none
  guard (BoundInvocation.distinct [obj,actual,want])
  let ts ← consume [.semi,.word "assert",.dot,.word "sameValue",.lp,.word actual,.comma,.word want] ts
  guard (← finish ts).isEmpty
  return ⟨fields,key,.define (e == "true"),.assign targetKey x,value,updates,list,expected,none⟩

def parse (ts : Runtime.Tokens) : Option Program := do
  let .word "var" :: .word name :: .eq :: ts ← JSONReviver.separated ts | none
  match ts with
  | .number 0 :: .semi :: ts => counted name ts
  | .lc :: ts => ordered name ts
  | _ => none

end JsProof.Test262.JSONGetterOrder
