import Test262ClassDefaultSyntax

/-!
Restrict variable roles and implicit stores. Only fresh declarations,
confirmed class targets and complete top-level commands are supported.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDefault
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open JsProof.Test262.Runtime (Lexeme)

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine)
open ObjectBox.Read (assertionEnd)

def term (t : Tokens) : Option (Term × Tokens) := do
  if let some (v,t) := ProxyOrigin.Read.literal t then return (.value v,t)
  if let some t := take [.word "typeof"] t then
    let (name,t) ← className t
    return (.typeof name,t)
  if let some t := take [.word "Object",.dot,.word "getPrototypeOf",.lp] t then
    let (x,t) ← name t
    let proto := take [.dot,.word "prototype"] t
    let t ← take [.rp] (proto.getD t)
    if let some more := take [.same] t then
      guard proto.isNone
      let (y,t) ← className more
      return (.comparePrototype x y,← take [.dot,.word "prototype"] t)
    return (.prototypeOf x proto.isSome,t)
  let (x,t) ← source t
  if let some t := take [.word "instanceof"] t then
    let (owner,t) ← className t
    return (.member x owner,t)
  if let some t := take [.lb] t then
    guard (x == "args")
    let (idx,t) ← natural t
    guard (idx ≤ 4)
    return (.property x (Assign.indexKey idx),← take [.rb] t)
  if let some t := take [.dot] t then
    guard (x != "f")
    if let some t := take [.word "prototype",.dot,.word "constructor"] t then
      return (.constructor x,t)
    let (prop,t) ← word t
    guard (["length","value","foobar","x","y","writable","enumerable","configurable",
      "prototype","name"].contains prop)
    return (.property x (key prop),t)
  return (.binding x,t)

def observe (t : Tokens) : Option (Command × Tokens) := do
  let (lhs,t) ← term (← same t)
  let (rhs,t) ← term (← take [.comma] t)
  return (.observe lhs rhs,← assertionEnd t)

def expects (t : Tokens) : Option (Command × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc] t
  let (name,t) ← className t
  if let some more := take [.dot,.word "apply",.lp,.word "obj",.comma,.word "arr",.rp] t then
    return (.callError name none,← assertionEnd (← take [.semi,.rc] more))
  let (values,t) ← call t
  return (.callError name (some values),← assertionEnd (← take [.semi,.rc] t))

def create (save : Option String) (t : Tokens) : Option (Command × Tokens) := do
  let (name,t) ← name (← take [.word "new"] t)
  let (args,t) := (call t).getD ([],t)
  return (.construct save name args,← take [.semi] t)

def poison (t : Tokens) : Option (Command × Tokens) := do
  let t ← take [.word "Array",.dot,.word "prototype",.lb,.word "Symbol",.dot,.word "iterator",.rb,
    .eq,.word "function",.lp,.rp,.lc,.word "throw"] t
  sameLine t
  let ⟨.str msg,_⟩::t ← take [.word "new",.word "Test262Error",.lp] t | none
  return (.poison msg,← take [.rp,.semi,.rc,.semi] t)

def reset (t : Tokens) : Option (Command × Tokens) := do
  let (value,t) ← natural (← take [.word "calls",.eq] t)
  return (.reset value,← take [.semi] t)

def init (name : String) (t : Tokens) : Option (Command × Tokens) := do
  if name == "args" then return (.variable name .empty,← take [.semi] t)
  let t ← take [.eq] t
  if name == "obj" then return (.variable name .ordinary,← take [.lc,.rc,.semi] t)
  if name == "count" || name == "calls" then
    let (n,t) ← natural t
    return (.variable name (.number n),← take [.semi] t)
  if name == "arr" then
    let (n,t) ← natural (← take [.word "new",.word "Array",.lp] t)
    guard (n ≤ 128)
    return (.variable name (.array n),← take [.rp,.semi] t)
  if name == "desc" || name == "descr" then
    let (owner,t) ← className (← take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] t)
    let proto := take [.dot,.word "prototype"] t
    let k := if proto.isSome then "constructor" else "prototype"
    let t ← take [.comma,.str (GeneratorMeta.ascii k),.rp,.semi] (proto.getD t)
    return (.variable name (.descriptor owner proto.isSome),t)
  if name == "f" then
    let (owner,t) ← className t
    let (vs,t) ← args 6 (← take [.dot,.word "bind",.lp,.lc,.rc,.comma] t)
    return (.variable name (.bound owner vs),← take [.semi] t)
  guard (["c","s","s1","s2","s3","ss2","ss3","s2prime","object","instance"].contains name)
  create (some name) t

def varDecl (t : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "const",.word "instance",.eq] t then
    return ← create (some "instance") t
  let (x,t) ← localName (← take [.word "var"] t)
  init x t

def command (t : Tokens) := definition t <|> expression t <|> varDecl t <|> create none t <|>
  reset t <|> poison t <|> observe t <|> expects t

def commands : Nat → Tokens → Option (List Command)
  | 0,_ => none
  | _+1,[] => some []
  | fuel+1,t => do
    if let some t := take [.word "var",.word "args",.comma,.word "that",.semi] t then
      return .variable "args" .empty :: .variable "that" .empty :: (← commands fuel t)
    let (c,t) ← command t
    return c :: (← commands fuel t)

end Read

def parse (t : Tokens) : Option Program := do
  let commands ← Read.commands 48 t
  guard (commands.any fun | .define .. => true | _ => false)
  guard (commands.any fun | .observe .. | .callError .. => true | _ => false)
  return ⟨commands⟩
end JsProof.Test262.ClassDefault
