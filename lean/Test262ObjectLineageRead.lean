import Test262ObjectLineageTerms

/-!
Read all declarations, initializers and assertions. No callbacks in
descriptors, parameter defaults, user-defined iteration or spread. The
new, direct and reflected invocation forms retain their own operands.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLineage
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyCall.Read (name)
open ProxyOrigin.Read (sameLine)
open ObjectBox.Read (literal fields literals property)
open ObjectBox.Read (assertionEnd endStatement)

def table : Nat → List (Key × Properties.Fields) → Reader (List (Key × Properties.Fields))
  | 0,_,_ => none
  | fuel+1,acc,t => do
    if let some t := take [.rc] t then return (acc.reverse,t)
    let (k,t) ← property t
    guard (k ≠ key "__proto__" ∧ !(acc.any (fun pair => decide (pair.1 = k))))
    let (fields,t) ← ProxyOrigin.Read.descriptor (← take [.colon] t)
    let next := (k,fields)::acc
    if let some t := take [.rc] t then return (next.reverse,t)
    table fuel next (← take [.comma] t)

def create (t : Tokens) : Option (Term × Tokens) := do
  let (proto,t) ← operand t
  if let some t := take [.rp] t then return (.create proto .absent,t)
  let t ← take [.comma] t
  if let some t := take [.lc] t then
    let (entries,t) ← table 10 [] t
    return (.create proto (.data entries),← take [.rp] t)
  let (v,t) ← operand t
  return (.create proto (.empty v),← take [.rp] t)

def construct (t : Tokens) : Option (Term × Tokens) := do
  let (target,t) ← operand t
  let (args,t) ← arguments .rb 12 (← take [.comma,.lb] t)
  if let some t := take [.rp] t then return (.invoke (.reflect none) target args,t)
  let (other,t) ← operand (← take [.comma] t)
  return (.invoke (.reflect (some other)) target args,← take [.rp] t)

def special (t : Tokens) : Option (Term × Tokens) := do
  if let some t := take [.word "typeof"] t then
    let (v,t) ← operand t
    return (.inspect .typeOf v,t)
  if let some t := take [.word "new"] t then
    let (x,t) ← word t
    let callee ← if simple.contains x then some (Atom.intrinsic x)
      else if Realm.scriptIdentifier x then some (.reference x) else none
    let (args,t) ← arguments .rp 12 (← take [.lp] t)
    return (.invoke .direct {atom := callee} args,t)
  if let some t := take [.word "Reflect",.dot,.word "construct",.lp] t then
    return ← construct t
  if let some t := take [.word "Object",.dot,.word "create",.lp] t then
    return ← create t
  if let some t := take [.word "Object",.dot,.word "prototype",.dot,
      .word "isPrototypeOf",.dot,.word "call",.lp] t then
    let (recv,t) ← operand t
    let (arg,t) ← one (← take [.comma] t)
    return (.contains true recv arg,t)
  if let some t := take [.word "Object",.dot,.word "prototype",.dot,
      .word "toString",.dot,.word "call",.lp] t then
    let (v,t) ← one t
    return (.inspect .stringTag v,t)
  if let some t := take [.word "Object",.dot,.word "isExtensible",.lp] t then
    let (v,t) ← one t
    return (.inspect .extensible v,t)
  let (obj,t) ← word t
  let (x,t) ← word (← take [.dot] t)
  guard (obj == "Object" || obj == "Reflect")
  let (v,t) ← one (← take [.lp] t)
  if x == "getPrototypeOf" then return (.get (obj == "Reflect") v,t)
  guard (obj == "Object" && (x == "getOwnPropertyNames" || x == "getOwnPropertySymbols"))
  return (.inspect (.namesLength (x == "getOwnPropertySymbols")) v,← take [.dot,.word "length"] t)

def simpleTerm (t : Tokens) : Option (Term × Tokens) := do
  if let some pair := special t then return pair
  let (left,t) ← operand t
  if let some t := take [.word "instanceof"] t then
    let (rhs,t) ← operand t
    return (.test left rhs,t)
  if let some t := take [.dot,.word "isPrototypeOf",.lp] t then
    let (v,t) ← one t
    return (.contains false left v,t)
  if let some t := take [.dot,.word "valueOf",.lp,.rp] t then
    return (.inspect .valueOf left,t)
  if let some t := take [.dot,.word "hasOwnProperty",.lp,
      .str (GeneratorMeta.ascii "prototype"),.rp] t then
    return (.inspect .ownPrototype left,t)
  if let some t := take [.lp] t then
    let (args,t) ← arguments .rp 12 t
    return (.invoke .call left args,t)
  return (.read left,t)

def term (t : Tokens) : Option (Term × Tokens) := do
  if let some t := take [.lp] t then
    let (v,t) ← simpleTerm t
    return (v,← take [.rp] t)
  simpleTerm t

def assertion (t : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.lp] t then
    let (v,t) ← term t
    return (.assert v,← assertionEnd t)
  if let some t := take [.dot,.word "throws",.lp,.word "TypeError",.comma,
      .word "function",.lp,.rp,.lc] t then
    let (v,tail) ← term t
    -- The callback owns its own this. It also rejects a leading
    -- function or object literal in expression-statement position.
    guard (!(t.take (t.length - tail.length)).any (fun q => decide (q.lexeme = .word "this")))
    guard ((take [.word "function"] t).isNone && (take [.lc] t).isNone)
    return (.throws v,← assertionEnd (← take [.semi,.rc] tail))
  let (op,t) ← word (← take [.dot] t)
  guard (op == "sameValue" || op == "notSameValue")
  let (a,t) ← term (← take [.lp] t)
  let (b,t) ← term (← take [.comma] t)
  return (.same (op == "sameValue") a b,← assertionEnd t)

def command (t : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "assert"] t then return ← assertion t
  if let some t := take [.word "function"] t then
    let (x,t) ← name t
    let (kind,t) ← functionBody t
    return (.function x kind,(take [.semi] t).getD t)
  if let some t := take [.word "class"] t then
    let (x,t) ← name t
    let t ← take [.word "extends",.word "Object",.lc,.rc] t
    return (.subclass x,(take [.semi] t).getD t)
  if let some t := take [.word "var"] t then
    let (x,t) ← name t
    if let some t := take [.eq] t then
      let (v,t) ← term t
      return (.declare x (some v),← endStatement t)
    return (.declare x none,← endStatement t)
  let (x,t) ← name t
  let proto := take [.dot,.word "prototype"] t
  let (v,t) ← term (← take [.eq] (proto.getD t))
  return ((if proto.isSome then .prototype x v else .assign x v),← endStatement t)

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
end JsProof.Test262.ObjectLineage
