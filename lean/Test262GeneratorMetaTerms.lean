import Test262GeneratorMetaLex

/-!
Member access and calls bind before typeof and !. Comparisons admit
only a single binary operator per unparenthesized expression. Function
bodies contain at most one delayed receiver assignment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMeta
open Values Objects

namespace Read

def body (star : Bool) (ts : Tokens) : Option (Body × Tokens) := do
  let ts ← take [.lp,.rp,.lc] ts
  if let some rest := take [.rc] ts then return (.empty,rest)
  guard star
  let (target,tail) ← name ts
  return (.capture target,← close (← take [.eq,.word "this"] tail))

def literal (ts : Tokens) : Option (Term × Tokens) := do
  if let some rest := take [.rc] ts then return (.literal none,rest)
  let mark := take [.star] ts
  let (x,ts) ← name (mark.getD ts)
  if let some rest := take [.lp,.rp,.lc,.rc,.rc] ts then
    return (.literal (some (x,.method mark.isSome)),rest)
  guard mark.isNone
  let (y,rest) ← name (← take [.colon] ts)
  return (.literal (some (x,.reference y)),← take [.rc] rest)

def funExpr (ts : Tokens) : Option (Term × Tokens) := do
  if let some rest := take [.lp,.rp,.lc,.rc] ts then return (.ordinary,rest)
  let ts ← take [.star] ts
  let (hint,ts) := match name ts with
    | none => (none,ts)
    | some (x,tail) => (some x,tail)
  let (b,tail) ← body true ts
  if let .capture dst := b then guard (hint != some dst)
  return (.generator hint b,tail)

def intrinsic (ts : Tokens) : Option (Test × Tokens) := do
  if let some tail := take [.word "isConstructor",.lp] ts then return (.ctor,tail)
  let ts ← take [.word "Object",.dot] ts
  let (op,ts) ← word ts
  let methodKind ← match op with
    | "getPrototypeOf" => some Test.prototype
    | "getOwnPropertyNames" => some .ownNames
    | "isExtensible" => some .extensible
    | _ => none
  return (methodKind,← take [.lp] ts)

def primary (nested : Reader Term) (ts : Tokens) : Option (Term × Tokens) := do
  if let some (v,tail) := datum ts then return (.datum v,tail)
  if let some tail := take [.word "function"] ts then return ← funExpr tail
  if let some tail := take [.lc] ts then return ← literal tail
  if let some tail := take [.word "Symbol",.lp,.rp] ts then return (.symbol,tail)
  if let some tail := take [.word "Function"] ts then return (.functionCtor,tail)
  if let some tail := take [.word "new"] ts then
    let (x,tail) ← name tail
    let (args,tail) ← arguments 16 (← take [.lp] tail)
    return (.construct x args,tail)
  if let some (op,tail) := intrinsic ts then
    let (e,rest) ← nested tail
    return (.inspect op e,← take [.rp] rest)
  if let some tail := take [.word "Object",.dot,.word "prototype",.dot,
        .word "hasOwnProperty",.dot,.word "call",.lp] ts then
    let (arg,tail) ← nested tail
    let (k,tail) ← property (← take [.comma] tail)
    return (.has false arg k,← take [.rp] tail)
  if let some tail := take [.lp] ts then
    let (e,tail) ← nested tail
    return (e,← take [.rp] tail)
  let (x,tail) ← name ts
  return (.binding x,tail)

def extendTerm : Nat → Term → Reader Term
  | 0,_,_ => none
  | n+1,e,ts => do
    if let some tail := take [.dot,.word "hasOwnProperty",.lp] ts then
      let (k,tail) ← property tail
      return ← extendTerm n (.has true e k) (← take [.rp] tail)
    if let some tail := take [.dot] ts then
      let (x,rest) ← word tail
      return ← extendTerm n (.field e (key x)) rest
    if let some tail := take [.lb] ts then
      let (k,rest) ← property tail
      return ← extendTerm n (.field e k) (← take [.rb] rest)
    if let some tail := take [.lp] ts then
      let (args,rest) ← arguments 16 tail
      return ← extendTerm n (.call e args) rest
    return (e,ts)

def operand (nested : Reader Term) (ts : Tokens) : Option (Term × Tokens) := do
  let (prefixOp,ts) := match ts with
    | ⟨.word "typeof",_⟩::tail => (some Test.kind,tail)
    | ⟨.bang,_⟩::tail => (some .negate,tail)
    | _ => (none,ts)
  let (e,tail) ← primary nested ts
  let (e,tail) ← extendTerm 12 e tail
  match prefixOp with
  | some op => return (.inspect op e,tail)
  | none => return (e,tail)

def expression : Nat → Reader Term
  | 0,_ => none
  | n+1,ts => do
    let (e,tail) ← operand (expression n) ts
    if let some rest := take [.different] tail then
      let (rhs,tail) ← operand (expression n) rest
      return (.different e rhs,tail)
    if let some rest := take [.word "instanceof"] tail then
      let (rhs,tail) ← operand (expression n) rest
      return (.instanceOf e rhs,tail)
    return (e,tail)

abbrev readTerm := expression 16

end Read
end JsProof.Test262.GeneratorMeta
