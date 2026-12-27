import Test262CompoundSyntax

/-!
Read every statement. The throw branch is checked even when proved
unreachable. Only a primitive of the matching brand is admitted as
an argument to new Boolean, new Number or new String.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Compound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Compound (Operator Binary Actions Arithmetic)
open ObjectBox (World State Brand lookup put)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd endStatement)

def operand (ts : Tokens) : Option (Operand × Tokens) := do
  if let some (v,rest) := literal ts then return (.literal v,rest)
  if let some t := take [.lc,.rc] ts then return (.emptyObject,t)
  if let some t := take [.word "Symbol",.lp] ts then
    let (.string description,t) ← stringKey t | none
    return (.symbol description,← take [.rp] t)
  if let some t := take [.word "new"] ts then
    let (brand,t) ← ObjectBox.Read.ctor t
    let (value,t) ← literal (← take [.lp] t)
    guard (decide (ObjectBox.wrapperType value = some brand))
    match brand with
    | .number | .string | .boolean =>
      return (.wrapper brand value,← take [.rp] t)
    | _ => none
  let (x,t) ← binding ts
  return (.binding x,t)

def update (name : String) (ts : Tokens) : Option (Expr × Tokens) := do
  let (op,t) ← operator ts
  let (rhs,t) ← operand t
  return (.update name op rhs,t)

def plain (ts : Tokens) : Option (Expr × Tokens) := do
  if let some t := take [.word "isNaN",.lp] ts then
    let (x,t) ← binding t
    return (.isNaN x,← take [.rp] t)
  let (value,t) ← operand ts
  -- A string literal and a primitive literal have no observable
  -- conversion hooks. Reduce their sum with the same addition rule
  -- as +=. A non-literal operand must not be folded here.
  if let .literal (.primitive (.text left)) := value then
    if let some more := take [.plus] t then
      let (.primitive right,rest) ← literal more | none
      let some (.normal result) := compute .add (.primitive (.text left)) (.primitive right) | none
      return (.operand (.literal result),rest)
  if let .binding x := value then
    if let some op := update x t then return op
  return (.operand value,t)

def expr (ts : Tokens) : Option (Expr × Tokens) := do
  if let some t := take [.lp] ts then
    let (expr,t) ← plain t
    return (expr,← take [.rp] t)
  plain ts

def diagnostic (ts : Tokens) : Option Tokens := do
  let t ← take [.word "throw"] ts
  sameLine t
  let (_,t) ← stringKey (← take [.word "new",.word "Test262Error",.lp] t)
  if let some t := take [.plus,.lp] t then
    let (_,t) ← binding t
    return ← take [.rp,.rp,.semi] t
  take [.rp,.semi] t

-- ASI before a fresh identifier-led assignment. The next token must
-- be an identifier, excluding continuation operators such as in.
def afterAssignment (ts : Tokens) : Option Tokens := do
  if let ⟨.word x,true⟩::rest := ts then
    if Realm.scriptIdentifier x && (operator rest).isSome then return ts
  endStatement ts

def command (ts : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp] ts then
    let (a,t) ← expr t
    let t ← take [.comma] t
    if let some (v,t) := literal t then return (.check .same a v,← assertionEnd t)
    let (expected,t) ← binding t
    return (.sameBinding a expected,← assertionEnd t)
  if let some t := take [.word "if",.lp] ts then
    let (a,t) ← expr t
    let (v,t) ← literal (← take [.word "!=="] t)
    let t ← diagnostic (← take [.rp,.lc] t)
    return (.check .strict a v,← take [.rc] t)
  let decl := take [.word "var"] ts
  let (x,t) ← binding (decl.getD ts)
  if let some t := take [.eq] t then
    let (e,t) ← expr t
    return (.assign decl.isSome x e,← afterAssignment t)
  if decl.isSome then return (.declare x,← endStatement t)
  let (e,t) ← update x t
  return (.evaluate e,← endStatement t)

def commands : Nat → Reader (List Command)
  | 0,_ => none
  | _+1,[] => some ([],[])
  | fuel+1,t => do
    let (c,t) ← command t
    let (cs,t) ← commands fuel t
    return (c::cs,t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (cs,[]) ← Read.commands (ts.length+1) ts | none
  return ⟨cs⟩
end JsProof.Test262.Compound
