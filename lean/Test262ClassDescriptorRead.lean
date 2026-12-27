import Test262ClassDescriptorSyntax

/-!
Class methods, numeric property names and the checks that call them.
The log-free setter language writes one declared Script binding or the
receiver's own backing field. A super reference keeps its lexical home.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open ClassShape (Name)
open ClassStatic (Kind)
open IntrinsicOwn (Part)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)

namespace Read
open ProtoRealm.Read (take Reader)
open ClassDefault.Read (same natural)
open ClassSchedule.Read (wordOf text)
open ProxyOrigin.Read (sameLine)
open ObjectBox.Read (assertionEnd)

def slot := wordOf ["x","y","staticX","staticY"]
def member := wordOf ["x","y","staticX","staticY","method","method2","staticMethod","staticMethod2"]
def owner := wordOf ["B","C"]

def naming (t : Tokens) : Option (Name × Tokens) := do
  if let some (n,t) := natural t then return (.index n,t)
  let (x,t) ← member t
  return (.fixed x,t)

def setter (t : Tokens) : Option (Body × Tokens) := do
  let (arg,t) ← wordOf ["v","_"] (← take [.lp] t)
  let t ← take [.rp,.lc] t
  if let some t := take [.rc] t then return (.simple .empty,t)
  if let some t := take [.word "this",.dot,.word "_x",.eq,.word arg,.semi,.rc] t then
    return (.cellWrite,t)
  let (x,t) ← slot t
  return (.simple (.store x),← take [.eq,.word arg,.semi,.rc] t)

def readBody (derived : Bool) (t : Tokens) : Option (Body × Tokens) := do
  let t ← take [.lp,.rp,.lc,.word "return"] t
  sameLine t
  if let some t := take [.word "this",.dot,.word "_x",.semi,.rc] t then return (.cellRead,t)
  if let some t := take [.word "super",.lb] t then
    guard derived
    let (n,t) ← natural t
    let t ← take [.rb] t
    let invoke := take [.lp,.rp] t
    return (.inheritAt n invoke.isSome,← take [.semi,.rc] (invoke.getD t))
  let (n,t) ← natural t
  return (.simple (.give n),← take [.semi,.rc] t)

def entry (derived : Bool) (t : Tokens) : Option (Entry × Tokens) := do
  let stat := take [.word "static"] t
  let (kind,t) := ClassShape.Read.kind (stat.getD t)
  guard (decide (kind ≠ .generator))
  let (name,t) ← naming t
  let (body,t) ← if kind = .setter then setter t else readBody derived t
  return (⟨stat.isSome,name,kind,body⟩,t)

def entries (derived : Bool) : Nat → Reader (List Entry)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let (m,t) ← entry derived t
    let (xs,t) ← entries derived n t
    return (m::xs,t)

def declaration (t : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← owner (← take [.word "class"] t)
  let derived := take [.word "extends",.word "B"] t
  let t ← take [.lc] (derived.getD t)
  let ctor := take [.word "constructor",.lp,.word "x",.rp,.lc,.word "this",.dot,.word "_x",
    .eq,.word "x",.semi,.rc] t
  guard (!derived.isSome || (x == "C" && ctor.isNone))
  let (members,t) ← entries derived.isSome 12 (ctor.getD t)
  guard (!members.isEmpty)
  return (.define ⟨x,derived.isSome,ctor.isSome,members⟩,t)

def inspect (t : Tokens) : Option (Command × Tokens) := do
  let (method,t) ← methodName t
  let (x,t) ← owner (← take [.lp] t)
  let proto := take [.dot,.word "prototype"] t
  let (label,t) ← text (← take [.comma] (proto.getD t))
  return (.inspect method x proto.isSome label,← take [.rp,.semi] t)

def create (t : Tokens) : Option (Command × Tokens) := do
  let (n,t) ← natural (← take [.word "var",.word "c",.eq,.word "new",.word "C",.lp] t)
  return (.create n,← take [.rp,.semi] t)

def base (t : Tokens) : Option (Base × Tokens) := do
  if let some t := take [.word "new",.word "C",.lp,.rp] t then return (.fresh,t)
  let (x,t) ← wordOf ["B","C","c"] t
  return (.bound x,t)

def reference (t : Tokens) : Option (Reference × Tokens) := do
  let (subject,t) ← base t
  if let some t := take [.lb] t then
    let (n,t) ← natural t
    return (⟨subject,.index n⟩,← take [.rb] t)
  let t ← take [.dot] t
  if let some t := take [.word "_x"] t then return (⟨subject,.fixed "_x"⟩,t)
  let (x,t) ← member t
  return (⟨subject,.fixed x⟩,t)

def expression (t : Tokens) : Option (Expr × Tokens) := do
  if let some (x,t) := slot t then return (.slot x,t)
  let (ref,t) ← reference t
  if let some t := take [.eq] t then
    let (n,t) ← natural t
    return (.set ref n,t)
  let invoke := take [.lp,.rp] t
  return (.get ref invoke.isSome,invoke.getD t)

def assertion (t : Tokens) : Option (Command × Tokens) := do
  let (e,t) ← expression (← same t)
  let (n,t) ← natural (← take [.comma] t)
  return (.same e n,← assertionEnd t)

def assign (t : Tokens) : Option (Command × Tokens) := do
  let (site,t) ← reference t
  let (n,t) ← natural (← take [.eq] t)
  return (.assign site n,← take [.semi] t)

def commands : Nat → Tokens → Option (List Command)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,t => do
    let (x,t) ← declaration t <|> create t <|> inspect t <|> assertion t <|> assign t
    return x::(← commands n t)
end Read

def parse (t : Tokens) : Option Program := do
  let (inspections,t) ← Read.inspectors [] 6 t
  guard (!inspections.isEmpty)
  let vars := ProtoRealm.Read.take [.word "var",.word "x",.comma,.word "staticX",.comma,
    .word "y",.comma,.word "staticY",.semi] t
  let cmds ← Read.commands 28 (vars.getD t)
  guard (cmds.any Command.declares && cmds.any Command.test)
  return ⟨inspections,vars.isSome,cmds⟩
end JsProof.Test262.ClassDescriptor
