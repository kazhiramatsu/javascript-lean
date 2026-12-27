import Test262ClassShapeDeclaration

/-!
The query grammar separates typeof from invocation, assignment and
own-property inspection. All effectful statements are replayed in order.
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

def tail (t : Tokens) : Option (Name × Tokens) := do
  if let some t := take [.dot] t then
    let (name,t) ← atom t
    return (.fixed name,t)
  index t

def site (t : Tokens) : Option (Site × Tokens) := do
  if let some t := take [.word "new"] t then
    let (id,t) ← owner t
    let (name,t) ← tail (← take [.lp,.rp] t)
    return (⟨id,.fresh,name⟩,t)
  let (id,t) ← owner t
  let proto := take [.dot,.word "prototype"] t
  let (name,t) ← tail (proto.getD t)
  return (⟨id,if proto.isSome then .proto else .ctor,name⟩,t)

def inspected (t : Tokens) : Option (Query × Tokens) := do
  let (name,t) ← owner (← take [.word "var",.word "instance",.eq,.word "new"] t)
  let t ← take [.semi,.word "var",.word "accessor",.eq,.word "Object",.dot,
      .word "getOwnPropertyDescriptor",.lp,.word name,.dot,.word "prototype",.comma]
      ((take [.lp,.rp] t).getD t)
  let (field,t) ← text t
  guard (field = GeneratorMeta.ascii "accessor")
  return (.inspect name,← take [.rp,.semi] t)

def target (t : Tokens) : Option (Selection × Tokens) := do
  if let some t := take [.word "instance",.dot,.word "method"] t then return (.method,t)
  let (x,t) ← wordOf ["get","set"] (← take [.word "accessor",.dot] t)
  return (if x = "get" then .getter else .setter,t)

def restricted (t : Tokens) : Option (Query × Tokens) := do
  let (q,t) ← target t
  let (slot,t) ← text (← take [.dot,.word "hasOwnProperty",.lp] t)
  let k ← [RestrictedKey.arguments,RestrictedKey.caller].find?
    (fun k => decide (slot = GeneratorMeta.ascii k.text))
  let (b,t) ← boolean (← take [.rp,.comma] t)
  return (.own q k b,← assertionEnd t)

def throws (t : Tokens) : Option (Query × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
      .word "function",.lp,.rp,.lc] t
  let ret := take [.word "return"] t
  let (q,t) ← if let some rest := ret then do
      sameLine rest
      target rest
    else target t
  let (name,t) ← wordOf ["caller","arguments"] (← take [.dot] t)
  let k := if name = "caller" then RestrictedKey.caller else RestrictedKey.arguments
  let t ← if ret.isSome then some t else take [.eq,.lc,.rc] t
  return (.throws q k ret.isNone,← assertionEnd (← take [.semi,.rc] t))

def check (t : Tokens) : Option (Query × Tokens) := do
  let t ← same t
  if let some t := take [.word "typeof"] t then
    if let some (s,t) := site t then
      let (expected,t) ← text (← take [.comma] t)
      return (.callable s expected,← assertionEnd t)
    let (x,t) ← owner t
    let (expected,t) ← text (← take [.comma] t)
    return (.binding x expected,← assertionEnd t)
  if let some t := take [.word "x",.comma] t then
    let (n,t) ← natural t
    return (.slot "x" n,← assertionEnd t)
  if let some pair := restricted t then return pair
  let (s,t) ← site t
  let invoke := take [.lp,.rp] t
  let (n,t) ← natural (← take [.comma] (invoke.getD t))
  return (.access s invoke.isSome n,← assertionEnd t)

def assign (t : Tokens) : Option (Query × Tokens) := do
  let (s,t) ← site t
  let (n,t) ← natural (← take [.eq] t)
  return (.assign s n,← take [.semi] t)

def queries : Nat → Tokens → Option (List Query)
  | 0,_ => none
  | _+1,[] => some []
  | fuel+1,t => do
    let (q,t) ← inspected t <|> throws t <|> check t <|> assign t
    return q::(← queries fuel t)

def start (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← natural (← take [.word "var",.word "x",.eq] t)
  return (n,← take [.semi] t)

def program (t : Tokens) : Option Program := do
  let initial := start t
  let (cls,t) ← declaration ((initial.map Prod.snd).getD t)
  let checks ← queries 24 t
  guard (checks.any Query.observation)
  return ⟨initial.map Prod.fst,cls,checks⟩
end Read

def parse := Read.program
end JsProof.Test262.ClassShape
