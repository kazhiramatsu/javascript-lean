import Test262JSONRawWriteRun

/-! Complete closed assertions. The object property grammar permits
quoted and identifier keys and nonnegative numeric literals. Decimal
keys use ToString on their rounded numeric value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONRawWrite
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open GeneratorMeta (ascii)
open Values (Text)

abbrev lexAll := JSONRaw.lexAll

def numericLabel (ts : Input) : Option (Text × Input) := do
  let (literal,tail) ← JSONStringNumber.magnitude false ts
  let n ← JSONDecimal.convert literal
  return (← NumberText.render n,tail)

def label (ts : Input) : Option (Text × Input) := do
  if let some pair := numericLabel ts then return pair
  JSONStringify.label ts

def items (expr : Reader Expr) : Nat → Reader (List Expr)
  | 0,_ => none
  | _+1,.rb :: tail => some ([],tail)
  | n+1,ts => do
    let (value,ts) ← expr ts
    match ts with
    | .rb :: rest => return ([value],rest)
    | .comma :: rest =>
      let (xs,tail) ← items expr n rest
      return (value::xs,tail)
    | _ => none

def entries (expr : Reader Expr) : Nat → Reader (List (Text × Expr))
  | 0,_ => none
  | _+1,.rc :: tail => some ([],tail)
  | n+1,ts => do
    let (key,.colon :: ts) ← label ts | none
    guard (key != ascii "__proto__")
    let (value,ts) ← expr ts
    match ts with
    | .rc :: rest => return ([(key,value)],rest)
    | .comma :: rest =>
      let (xs,tail) ← entries expr n rest
      return ((key,value)::xs,tail)
    | _ => none

def expression : Nat → Reader Expr
  | 0,_ => none
  | n+1,.lb :: ts => do
    let (xs,tail) ← items (expression n) 257 ts
    return (.array xs,tail)
  | n+1,.lc :: ts => do
    let (xs,tail) ← entries (expression n) 257 ts
    return (.record xs,tail)
  | _+1,ts => do
    let (input,tail) ← JSONRaw.call ts
    return (.raw input,tail)

def assertion (ts : Input) : Option (Assertion × Input) := do
  let ts ← consume [.word "assert",.dot,.word "sameValue",.lp,
    .word "JSON",.dot,.word "stringify",.lp] ts
  let (expr,.rp :: .comma :: .str expected :: tail) ← expression 32 ts | none
  return (⟨expr,expected⟩,← finish tail)

def statements : Nat → Input → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let (a,ts) ← assertion ts
    return a :: (← statements n ts)

def parse (ts : Runtime.Tokens) : Option Program := do
  let ts ← JSONRaw.separated ts
  guard (!ts.isEmpty)
  statements 257 ts

end JsProof.Test262.JSONRawWrite
