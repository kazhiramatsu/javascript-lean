import Test262ClassShapeSyntax

/-!
Closed declarations admit only constant keys. Restricted identifiers
are property names, never bindings. A return value starts on the same
line as return. Direct super() requires a derived constructor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open ClassStatic (blank)
open Classes.Restricted (RestrictedKey)

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine)
open ClassDefault.Read (natural same)
open ClassSchedule.Read (wordOf text boolean endClass)
open ObjectBox.Read (assertionEnd)

def owner := wordOf ["A","B","C","Class"]
def atom := wordOf ["method","accessor","eval","arguments"]

def index (t : Tokens) : Option (Name × Tokens) := do
  let (n,t) ← natural (← take [.lb] t)
  return (.index n,← take [.rb] t)

def property (t : Tokens) : Option (Name × Tokens) := do
  if let some (x,t) := atom t then return (.fixed x,t)
  index t

def kind (t : Tokens) : ClassStatic.Kind × Tokens :=
  if let some t := take [.word "get"] t then (.getter,t)
  else if let some t := take [.word "set"] t then (.setter,t)
  else if let some t := take [.star] t then (.generator,t)
  else (.method,t)

def code (tag : ClassStatic.Kind) (t : Tokens) : Option (Code × Tokens) := do
  if tag = .setter then
    let (arg,t) ← wordOf ["v","x","_"] (← take [.lp] t)
    let t ← take [.rp,.lc] t
    if let some t := take [.rc] t then return (.empty,t)
    guard (arg = "v")
    return (.store "x",← take [.word "x",.eq,.word "v",.semi,.rc] t)
  let t ← take [.lp,.rp,.lc] t
  if let some t := take [.rc] t then return (.empty,t)
  guard (tag ≠ .generator)
  let t ← take [.word "return"] t
  sameLine t
  let (n,t) ← natural t
  return (.give n,← take [.semi,.rc] t)

def member (t : Tokens) : Option (Member × Tokens) := do
  let stat := take [.word "static"] t
  let (tag,t) := kind (stat.getD t)
  let (name,t) ← property t
  let (body,t) ← code tag t
  return (⟨stat.isSome,name,tag,body⟩,t)

def members : Nat → Tokens → Option (List Member × Tokens)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rc] t then return ([],t)
    if let some t := take [.semi] t then return ← members n t
    let (item,t) ← member t
    let (rest,t) ← members n t
    return (item::rest,t)

def constructor (derived : Bool) (t : Tokens) : Option (Body × Tokens) := do
  let some t := take [.word "constructor",.lp,.rp,.lc] t | return (.implicit,t)
  if derived then
    return (.forward,← take [.word "super",.lp,.rp,.semi,.rc] t)
  return (.empty,← take [.rc] t)

def declaration (t : Tokens) : Option (Declaration × Tokens) := do
  let candidate := take [.word "class",.word "A",.lc,.rc] t
  let parent := candidate.bind fun rest =>
    let after := (take [.semi] rest).getD rest
    if (take [.word "class",.word "B"] after).isSome ||
        (take [.word "var",.word "B"] after).isSome then some rest else none
  let start := if let some rest := parent then
    (take [.semi] rest).getD rest else t
  let expr := take [.word "var"] start
  let t ← if let some t := expr then some t else take [.word "class"] start
  let (name,t) ← owner t
  let t ← if expr.isSome then take [.eq,.word "class"] t else some t
  let localName := if expr.isSome then owner t else none
  let t := (localName.map Prod.snd).getD t
  let t ← if parent.isSome then do
      guard (name = "B" ∧ localName.isNone = true)
      take [.word "extends",.word "A"] t
    else some t
  let (body,t) ← constructor parent.isSome (← take [.lc] t)
  let (items,t) ← members 10 t
  return (⟨name,expr.isSome,localName.map Prod.fst,parent.isSome,body,items⟩,
      ← endClass expr.isSome t)
end Read
end JsProof.Test262.ClassShape
