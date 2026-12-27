import Test262IntrinsicIntegritySyntax

/-!
Read assertions on a single intact Object method. An alias is a declared
receiver reference. A result comparison must use the binding just initialized.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicIntegrity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyCall.Read (init assertionEnd)

def api : Reader API
  | ⟨.word "isExtensible",_⟩::ts => some (.extensible,ts)
  | ⟨.word "isSealed",_⟩::ts => some (.sealed,ts)
  | ⟨.word "isFrozen",_⟩::ts => some (.frozen,ts)
  | _ => none

def subject (alias : Option String) (ts : Tokens) : Option (Subject × Tokens) := do
  if let some name := alias then
    return (.global,← take [.word name] ts)
  if let some (.primitive d,t) := ProxyOrigin.Read.literal ts then return (.scalar d,t)
  if let some t := take [.word "Function",.dot,.word "constructor"] ts then return (.functionCtor,t)
  let (x,t) ← word ts
  if x == "this" || x == "globalThis" then return (.global,t)
  if let some t := take [.dot,.word "prototype"] t then return (.prototype x,t)
  return (.intrinsic x,t)

def query (alias : Option String) (t : Tokens) : Option ((API × Subject) × Tokens) := do
  let (api,t) ← api (← take [.word "Object",.dot] t)
  let (subject,t) ← subject alias (← take [.lp] t)
  return ((api,subject),← take [.rp] t)

def bit : Reader Bool
  | ⟨.word "true",_⟩::t => some (true,t)
  | ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def expected (t : Tokens) : Option Bool := do
  let (b,t) ← bit (← take [.comma] t)
  let [] ← assertionEnd t | none
  return b

def truth (alias : Option String) (t : Tokens) : Option Program := do
  let t ← take [.word "assert",.lp] t
  let (neg,t) := match take [.bang] t with
    | some t => (true,t)
    | none => (false,t)
  let ((api,x),t) ← query alias t
  let [] ← assertionEnd t | none
  let use := match alias with
    | some name => Use.alias name neg
    | none => Use.truth neg
  return ⟨api,x,use⟩
end Read

def parse (ts : Tokens) : Option Program := do
  let same : List Runtime.Lexeme := [.word "assert",.dot,.word "sameValue",.lp]
  if let some (name,t) := ProxyCall.Read.init ts then
    if let some t := ProtoRealm.Read.take [.word "this",.semi] t then
      return ← Read.truth (some name) t
    let ((api,x),t) ← Read.query none t
    let t ← ProtoRealm.Read.take (.semi::same ++ [.word name]) t
    return ⟨api,x,.store name (← Read.expected t)⟩
  if let some t := ProtoRealm.Read.take same ts then
    let ((api,x),t) ← Read.query none t
    return ⟨api,x,.same (← Read.expected t)⟩
  Read.truth none ts
end JsProof.Test262.IntrinsicIntegrity
