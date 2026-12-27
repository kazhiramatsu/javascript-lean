import Test262BindingLex

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring

namespace Read

-- A closed zero-argument routine can mutate counters, throw a particular
-- error, or suspend at a bare yield. Retain all code following a throw.
def instructions (generator : Bool) : Nat → Reader (List Instruction)
  | 0, _ => none
  | _+1, ⟨.rc,_⟩ :: rest => some ([], rest)
  | n+1, ⟨.word "yield",_⟩ :: ⟨.semi,_⟩ :: ts => do
    guard generator
    let (tail,rest) ← instructions generator n ts
    return (.pause :: tail, rest)
  | n+1, t@⟨.word "throw",_⟩ :: ts => do
    let (e,ts) ← Runtime.Parse.exception false (t :: ts)
    let (tail,rest) ← instructions generator n ts
    return (.raise e :: tail, rest)
  | _+1, ⟨.word "return",_⟩ :: t@⟨_,false⟩ :: ts => do
    let (v, ⟨.semi,_⟩ :: ⟨.rc,_⟩ :: rest) ← ref (t :: ts) | none
    return ([.finish v], rest)
  | n+1, ⟨.word x,_⟩ :: ⟨.addEq,_⟩ :: ⟨.number 1,_⟩ :: ⟨.semi,_⟩ :: ts
  | n+1, ⟨.word x,_⟩ :: ⟨.increment,false⟩ :: ⟨.semi,_⟩ :: ts => do
    guard (variableName x)
    let (tail,rest) ← instructions generator n ts
    return (.bump x :: tail,rest)
  | _, _ => none

def fnBody (generator : Bool) (ts : Tokens) : Option (Routine × Tokens) := do
  let ts ← take [.lp,.rp,.lc] ts
  let (body,tail) ← instructions generator (ts.length + 1) ts
  return (⟨generator,body⟩,tail)

def star : Reader Bool
  | ⟨.star,_⟩ :: ts => some (true,ts)
  | ts => some (false,ts)

def functionExpr (wrapped discard : Bool) (ts : Tokens) : Option (Expr × Tokens) := do
  let (gen, ts) ← star ts
  let (name,ts) := match ts with
    | ⟨.word x,_⟩ :: rest => (some x,rest)
    | _ => (none,ts)
  let (fn, ts) ← fnBody gen ts
  let ts ← if wrapped then take [.rp] ts else some ts
  if let some rest := parent ts then
    guard (name.isNone && !discard)
    return (.immediate fn,rest)
  guard (fn.code.isEmpty && !name.any (fun x => !identifier x))
  let actual := if discard then Name.explicit "" else (name.map Name.explicit).getD .inferred
  let kind := if gen then FunctionKind.generator else .ordinary
  return (.literal kind actual,ts)

def classExpr : Reader Expr
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: rest => some (.literal .classValue .inferred,rest)
  | ⟨.word x,_⟩ :: ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: rest => do
    guard (identifier x)
    return (.literal .classValue (.explicit x),rest)
  | ts => do
    let rest ← take [.lc,.word "static",.word "name",.lp,.rp,.lc,.rc,.rc] ts
    return (.literal .classValue .staticMethod,rest)

def hiddenGetter (ts : Tokens) : Option (Expr × Tokens) := do
  let ts ← take [.dot,.word "defineProperty",.lp,.lc,.rc,.comma] ts
  let ⟨.str units,_⟩ :: ts := ts | none
  let k := Key.name (← stringName units)
  let ts ← take [.comma,.lc,.word "get",.colon,.word "function"] ts
  let (fn,tail) ← fnBody false ts
  let more ← take [.rc,.rp] tail
  return (.getter k fn.code false,more)

def visibleGetter (ts : Tokens) : Option (Expr × Tokens) := do
  let (k,ts) ← key ts
  let (fn,ts) ← fnBody false ts
  let ts ← take [.rc] ts
  return (.getter k fn.code true,ts)

def entry (expr : Reader Expr) (ts : Tokens) : Option ((Key × Expr) × Tokens) := do
  let (k,⟨.colon,_⟩ :: more) ← key ts | none
  -- Ordinary object literals here use non-index names, so the copy
  -- order of the own string keys is exactly their creation order.
  let .name _ := k | none
  let (v,tail) ← expr more
  match v with
  | .literal .. => none
  | _ => return ((k,v),tail)

def expressionAt : Nat → Reader Expr
  | 0, _ => none
  | _+1, ⟨.word "Symbol",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let tail := match ts with
      | ⟨.str _,_⟩ :: rest => rest
      | _ => ts
    return (.freshSymbol,← take [.rp] tail)
  | _+1, ⟨.word "Object",_⟩ :: ts => hiddenGetter ts
  | _+1, ⟨.word "class",_⟩ :: ts => classExpr ts
  | _+1, ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.arrow,false⟩ :: ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: ts =>
    some (.literal .arrow .inferred,ts)
  | _+1, ⟨.lp,_⟩ :: ⟨.number 0,_⟩ :: ⟨.comma,_⟩ :: ⟨.word "function",_⟩ :: ts =>
    functionExpr true true ts
  | _+1, ⟨.lp,_⟩ :: ⟨.word "function",_⟩ :: ts => functionExpr true false ts
  | _+1, ⟨.word "function",_⟩ :: ts => functionExpr false false ts
  | _+1, ⟨.increment,_⟩ :: ts => do
    let (x,ts) ← variableId ts
    return (.bump x,ts)
  | _+1, ⟨.word x,_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ts => do
    guard (variableName x)
    return (.invoke x,ts)
  | n+1, ⟨.lb,_⟩ :: ts => do
    let hole := Expr.atom (.const .undef)
    let (xs,ts) ← items .rb (some hole) (expressionAt n) (ts.length+1) ts
    return (.array xs,ts)
  | _+1, ⟨.lc,_⟩ :: ⟨.word "get",_⟩ :: ts => visibleGetter ts
  | n+1, ⟨.lc,_⟩ :: ts => do
    let (xs,ts) ← items .rc none (entry (expressionAt n)) (ts.length+1) ts
    guard (distinct (xs.map Prod.fst))
    return (.object xs,ts)
  | _+1, ts => do
    let (v,ts) ← ref ts
    return (.atom v,ts)

def expr := expressionAt 16

end Read

end JsProof.Test262.Destructuring
