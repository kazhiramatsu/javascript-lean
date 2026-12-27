import Test262WriteLex

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Write

open JsProof.Test262.Destructuring.Read
namespace Decode

def special (x : String) := ["eval","arguments","yield"].contains x
def name (x : String) := variableName x || special x

def targetId : Reader String
  | ⟨.word x,_⟩ :: rest => if name x then some (x,rest) else none
  | _ => none

-- The flag assignment belongs to the getter, not to its definition.
def getter (ts : Tokens) : Option ((Key × List Instruction) × Tokens) := do
  let (k,ts) ← key ts
  let more ← take [.lp,.rp,.lc] ts
  if let some (dest,tail) := variableId more then
    let tail ← take [.eq,.word "true",.semi,.rc] tail
    return ((k,[.setTrue dest]),tail)
  let (body,tail) ← instructions false (more.length+1) more
  return ((k,body),tail)

def setter (ts : Tokens) : Option ((Key × Setter) × Tokens) := do
  let (k,⟨.lp,_⟩ :: more) ← key ts | none
  let (param,more) ← variableId more
  let more ← take [.rp,.lc] more
  if let some (e,tail) := Runtime.Parse.exception false more then
    return ((k,.raise e),← take [.rc] tail)
  let (dest,rest) ← variableId more
  guard (dest != param)
  let more ← take [.eq,.word param,.semi,.rc] rest
  return ((k,.capture dest),more)

def accessor (ts : Tokens) : Option (Expr × Tokens) := do
  let (pair,ts) ← (match ts with
    | ⟨.word "get",_⟩ :: more => do
      let (p,rest) ← getter more
      return (some p,← take [.comma] rest)
    | _ => some (none,ts))
  let ((k,set),tail) ← setter (← take [.word "set"] ts)
  if let some (gk,_) := pair then guard (gk = k)
  return (.accessor k (pair.map Prod.snd) set,← (take [.rc] tail <|> take [.comma,.rc] tail))

def namedEntry (ts : Tokens) : Option (Expr × Tokens) := do
  let (keyExpr,⟨.rb,_⟩ :: ⟨.colon,_⟩ :: ts) ← expr ts | none
  let (v,⟨.comma,_⟩ :: rest) ← expr ts | none
  if let .literal .. := v then none
  let (more,tail) ← items .rc none (entry expr) (rest.length+1) rest
  guard (distinct (more.map Prod.fst))
  return (.computedFirst keyExpr v more,tail)

def value (ts : Tokens) : Option (Expr × Tokens) := do
  match ts with
  | ⟨.word "Object",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "defineProperty",_⟩ :: ts =>
    let ⟨.str k,_⟩ :: ts ← take [.lp,.lc,.rc,.comma] ts | none
    let ts ← take [.comma,.lc,.word "set",.colon,.word "function",.lp] ts
    let (_,ts) ← variableId ts
    let (e,tail) ← throwStatement (← take [.rp,.lc] ts)
    return (.hiddenSetter (← stringKey k) (.raise e),← take [.rc,.rc,.rp] tail)
  | ⟨.word x,_⟩ :: ⟨.eq,_⟩ :: ⟨.word "true",_⟩ :: tail =>
    guard (variableName x)
    return (.setTrue x,tail)
  | ⟨.word x,_⟩ :: ⟨.addEq,_⟩ :: ⟨.number 1,_⟩ :: tail =>
    guard (variableName x)
    return (.bump x,tail)
  | ⟨.word x,_⟩ :: ⟨.word "*=",_⟩ :: ⟨.number n,_⟩ :: tail =>
    guard (variableName x)
    return (.times x n,tail)
  | ⟨.word x,_⟩ :: ⟨.dot,_⟩ :: ⟨.word k,_⟩ :: tail =>
    if variableName x && fieldName k then return (.readProperty x (.name k),tail)
    expr ts
  | ⟨.str l,_⟩ :: ⟨.plus,_⟩ :: ⟨.str r,_⟩ :: tail =>
    return (.concat l r,tail)
  | ⟨.str k,_⟩ :: ⟨.word "in",_⟩ :: ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: tail =>
    return (.inEmpty (← stringName k),tail)
  | ⟨.lb,_⟩ :: ⟨.lc,_⟩ :: ⟨.lb,_⟩ :: rest => do
    let (v,⟨.rb,_⟩ :: tail) ← namedEntry rest | none
    return (.array [v],tail)
  | ⟨.lc,_⟩ :: ⟨.lb,_⟩ :: rest => namedEntry rest
  | ⟨.lc,_⟩ :: rest => accessor rest <|> expr ts
  | ⟨.word x,_⟩ :: rest =>
    if special x then return (.atom (.read x),rest)
    expr ts
  | _ => expr ts

def grammar : PatternMode := {value, name, allowMember := true}

def fieldTarget (obj : Expr) (ts : Tokens) : Option (Parsed × Tokens) := do
  match ts with
  | ⟨.dot,_⟩ :: ⟨.word k,_⟩ :: rest =>
    guard (fieldName k)
    return ((.member obj (.key (.name k)),[]),rest)
  | ⟨.lb,_⟩ :: more =>
    let (e,⟨.rb,_⟩ :: tail) ← value more | none
    return ((.member obj (.computed e),[]),tail)
  | _ => none

def target : Nat → Reader Parsed
  | 0, _ => none
  | n+1, ⟨.lb,_⟩ :: ts => do
    let (ps,tail) ← parts grammar (target n) false .rb (ts.length+1) ts
    return ((.array (ps.map Prod.fst),ps.flatMap Prod.snd),tail)
  | n+1, t@⟨.lc,_⟩ :: ts => do
    if let some (obj,more) := value (t :: ts) then
      if let some ref := fieldTarget obj more then return ref
    let (ps,tail) ← parts grammar (target n) true .rc (ts.length+1) ts
    return ((.object (ps.map Prod.fst),ps.flatMap Prod.snd),tail)
  | _+1, ts => do
    let (x,ts) ← targetId ts
    if let some ref := fieldTarget (.atom (.read x)) ts then return ref
    return ((.bind x,[x]),ts)

def targetPattern (ts : Tokens) : Option (Parsed × Tokens) := do
  let ((p,xs),tail) ← target 10 ts
  match p with
  | .array _ | .object _ => return ((p,xs),tail)
  | _ => none

end Decode

end JsProof.Test262.Destructuring.Write
