import Test262JSONCallbackRun

/-! Return expressions may capture an outer binding. A name bound by
a callback cannot silently resolve to the outer binding. The dedicated
conditional permits a strict key comparison and a literal assertion
on the second argument before replacing the value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.JSONCallback
open BoundInvocation (Reader Input)
open Values (Text)
open GeneratorMeta (ascii)
open JSONStringValue (Term)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

abbrev lexAll := NumberRange.lexAll

def allowed (params : List String) : Nat → Term → Bool
  | 0,_ => false
  | _+1,.literal _ => true
  | _+1,.variableRef x => !params.contains x
  | n+1,.array xs => xs.all (fun item => item.all (allowed params n))
  | n+1,.record xs => xs.all (fun item => allowed params n item.2)
  | _+1,_ => false

def plain (params : List String) (ts : Input) : Option (Term × Input) := do
  let (term,ts) ← JSONStringify.term 32 ts
  guard (allowed params 32 term)
  return (term,ts)

def result (params : List String) : Reader Term
  | .word "return" :: ts => do
    let (value,.semi :: tail) ← plain params ts | none
    return (value,tail)
  | _ => none

def expected (name : String) (ts : Input) : Option (Option JSONDirect.Literal × Input) := do
  if let .word "assert" :: rest := ts then
    let ts ← consume [.dot,.word "sameValue",.lp,.word name,.comma] rest
    let (test,ts) ← JSONStringify.scalar ts
    return (some test,← finish ts)
  return (none,ts)

def body (params : List String) (ts : Input) : Option (Body × Input) := do
  if let .word "if" :: rest := ts then
    let [k,v] := params | none
    let .str label :: .rp :: .lc :: ts ← consume [.lp,.word k,.same] rest | none
    let (test,ts) ← expected v ts
    let (expr,ts) ← result params ts
    let ts ← consume [.rc,.word "return",.word v,.semi,.rc] ts
    return (.choose label test expr,ts)
  if let .word "throw" :: _ := ts then
    let .rc :: rest ← JSONStringMethods.thrown ts | none
    return (.fail,rest)
  let (expr,.rc :: rest) ← result params ts | none
  return (.give expr,rest)

def callback : Reader Body
  | .word "function" :: .lp :: .rp :: .lc :: ts => body [] ts
  | .word "function" :: .lp :: .word k :: .comma :: .word v :: .rp :: .lc :: ts => do
    guard (BoundInvocation.distinct [k,v])
    body [k,v] ts
  | _ => none

def getterBody : Reader Body
  | .word "delete" :: .word "this" :: ts => do
    let (.string field,.semi :: ts) ← JSONMember.field ts | none
    let (expr,.rc :: rest) ← result [] ts | none
    return (.erase field expr,rest)
  | ts => body [] ts

def entry (expr : Reader Expr) (ts : Input) : Option ((Text × Expr) × Input) := do
  if let .word "get" :: more := ts then
    if let some (key,.lp :: .rp :: .lc :: ts) := JSONStringify.label more then
      guard (key != ascii "__proto__")
      let (fn,tail) ← getterBody ts
      return ((key,.getter fn),tail)
  let (key,.colon :: ts) ← JSONStringify.label ts | none
  guard (key != ascii "__proto__")
  let (value,tail) ← expr ts
  return ((key,value),tail)

def entries (expr : Reader Expr) : Nat → Reader (List (Text × Expr))
  | 0,_ => none
  | _+1,.rc :: rest => some ([],rest)
  | n+1,ts => do
    let (pair,rest) ← entry expr ts
    match rest with
    | .rc :: tail => return ([pair],tail)
    | .comma :: tail =>
      let (xs,tail) ← entries expr n tail
      return (pair :: xs,tail)
    | _ => none

def expression : Nat → Reader Expr
  | 0,_ => none
  | n+1,.lc :: ts => do
    let (xs,ts) ← entries (expression n) 257 ts
    return (.record xs,ts)
  | _+1,ts => do
    if let some (fn,tail) := callback ts then return (.fn fn,tail)
    let (term,tail) ← plain [] ts
    return (.term term,tail)

end JsProof.Test262.JSONCallback
