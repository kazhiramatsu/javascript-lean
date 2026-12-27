import Test262ObjectLiteralRead

/-!
Keys used by member access are literal names, strings, or exact integer
indices. A helper call is parsed separately from method invocation. No
arbitrary function body, spread or property-key expression is skipped.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLiteral
open Values Objects

namespace Read

def property (ts : Tokens) : Option (Text × Tokens) := do
  if let ⟨.dot,_⟩::⟨.word x,_⟩::rest := ts then return (unitCodes x,rest)
  let (k,tail) ← scalarKey (← take [.lb] ts)
  return (k,← take [.rb] tail)

def descriptor (ts : Tokens) : Option ((String × Text) × Tokens) := do
  let (x,ts) ← name (← take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] ts)
  let (k,ts) ← text (← take [.comma] ts)
  return ((x,k),← take [.rp] ts)

def expr (ts : Tokens) : Option (Expr × Tokens) := do
  if let some rest := take [.word "Object",.dot,.word "prototype"] ts then
    if let some tail := take [.dot,.word "toString"] rest then return (.toStringFunction,tail)
    return (.root,rest)
  if let some rest := take [.word "Object",.dot,.word "getPrototypeOf",.lp] ts then
    let (x,tail) ← name rest
    let tail ← take [.rp] tail
    if let some stop := take [.dot,.word "name"] tail then return (.prototypeName x,stop)
    return (.prototype x,tail)
  if let some ((x,k),tail) := descriptor ts then return (.snapshot x k,tail)
  if let some (x,tail) := name ts then
    if let some rest := take [.word "instanceof",.word "Object"] tail then return (.instance x,rest)
    if let some (k,rest) := property tail then
      if let some args := take [.lp] rest then
        if let some stop := take [.rp] args then return (.call x k none,stop)
        let (value,args) ← primitive args
        return (.call x k (some value),← take [.rp] args)
      return (.field x k,rest)
  let (r,tail) ← reference ts
  return (.ref r,tail)

def term (ts : Tokens) : Option (Term × Tokens) := do
  let op := take [.word "typeof"] ts
  let (e,ts) ← expr (op.getD ts)
  if op.isSome then
    if let .instance .. := e then none
  return (⟨op.isSome,e⟩,ts)

def opaqueInput (ts : Tokens) : Option (Opaque × Tokens) := do
  if let some rest := take [.word "this"] ts then return (.global,rest)
  if let some rest := take [.lb] ts then
    let (a,tail) ← primitive rest
    let (b,tail) ← primitive (← take [.comma] tail)
    return (.array a b,← take [.rb] tail)
  let ⟨.word "new",_⟩::⟨.word type,_⟩::rest := ts | none
  guard (["Number","String","Boolean"].contains type)
  let (v,tail) ← primitive (← take [.lp] rest)
  return (.boxed type v,← take [.rp] tail)

def initial (ts : Tokens) : Option (Initial × Tokens) := do
  if let some ((x,k),tail) := descriptor ts then return (.snapshot x k,tail)
  if let some (items,tail) := literal ts then return (.literal items,tail)
  if let some (code,tail) := evaluation ts then return (.evalText code,tail)
  if let some (item,tail) := opaqueInput ts then return (.opaque item,tail)
  let (v,tail) ← source ts
  return (.source v,tail)

def declaration (ts : Tokens) : Option (Statement × Tokens) := do
  let (x,ts) ← name (← take [.word "var"] ts)
  if let some rest := take [.semi] ts then return (.declare x none,rest)
  let (value,tail) ← initial (← take [.eq] ts)
  return (.declare x (some value),← take [.semi] tail)

def assign (ts : Tokens) : Option (Statement × Tokens) := do
  let (x,ts) ← name ts
  if let some rest := take [.eq] ts then
    let (items,tail) ← literal rest
    return (.assign x items,← take [.semi] tail)
  let (k,ts) ← property ts
  let (v,ts) ← primitive (← take [.eq] ts)
  return (.write x k v,← take [.semi] ts)

end Read
end JsProof.Test262.ObjectLiteral
