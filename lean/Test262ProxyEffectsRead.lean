import Test262ProxyEffectsTrap

/-!
One direct proxy, one optional named target and one optional result slot.
Binding guards keep reflected operations distinct from syntax-sensitive ones.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word name Reader)
open ProxyOrigin.Read (stringKey literal sameLine putField params formal init reserve varTarget member distinct)

def optionDecl {α : Type} (read : Reader α) (ts : Tokens) : Option α × Tokens :=
  match read ts with
  | some (v,t) => (some v,t)
  | none => (none,ts)

def source (obj : Option (String × Target)) (ts : Tokens) :
    Option ((Target × Option String × Option String) × Tokens) := do
  if let some (x,target) := obj then
    if let some rest := take [.word x] ts then return ((target,some x,none),rest)
    let .ordinary false [] := target | none
  let (target,t) ← ProxyOrigin.Read.target ts
  return ((target,none,obj.map Prod.fst),t)

def plan (ts : Tokens) : Option (Plan × Tokens) := do
  let (r₁,t) := optionDecl register ts
  let (obj,t) := optionDecl varTarget t
  let (r₂,t) := optionDecl register t
  guard (r₁.isNone || r₂.isNone)
  let r := (r₁ <|> r₂).getD .unused
  let (desc,t) := optionDecl varDescriptor t
  let (changes,t) := match obj with
    | some (x,_) => (edit x desc t).getD ([],t)
    | none => ([],t)
  let (handler,t) := optionDecl (varTrap r) t
  let (p,t) ← init t
  let names := [r.binding,obj.map Prod.fst,desc.map Prod.fst,handler.map Prod.fst,some p]
  guard (distinct names)
  let ((target,binding,other),t) ← source obj (← take [.word "new",.word "Proxy",.lp] t)
  guard (target.plain && (other.isNone || changes.isEmpty))
  let (fn,t) ← ProxyOrigin.Read.alias (trap r) handler (← take [.comma] t)
  return (⟨r,target,binding,changes,other,fn,p,names⟩,← take [.rp,.semi] t)

def reflected (x : String) (ts : Tokens) : Option (Operation × Tokens) := do
  let (f,t) ← word ts
  let t ← take [.lp,.word x] t
  if f == "preventExtensions" then return (.prevent,← take [.rp] t)
  let (k,t) ← stringKey (← take [.comma] t)
  match f with
  | "set" =>
    let (v,t) ← literal (← take [.comma] t)
    return (.set k v true,← take [.rp] t)
  | "deleteProperty" => return (.erase k true,← take [.rp] t)
  | "defineProperty" =>
    let (d,t) ← ProxyOrigin.Read.descriptor (← take [.comma] t)
    return (.define k d,← take [.rp] t)
  | _ => none

def builtin (x : String) (ts : Tokens) : Option (Operation × Tokens) := do
  let (f,t) ← word ts
  let t ← take [.lp,.word x] t
  match f with
  | "isExtensible" => return (.extensible,← take [.rp] t)
  | "getOwnPropertyDescriptor" =>
    let (k,t) ← stringKey (← take [.comma] t)
    return (.own k,← take [.rp] t)
  | "getOwnPropertyNames" => return (.keys false,← take [.rp] t)
  | "keys" => return (.keys true,← take [.rp] t)
  | _ => none

def operation (x : String) (ts : Tokens) : Option (Operation × Tokens) := do
  if let some t := take [.word "Reflect",.dot] ts then return ← reflected x t
  if let some t := take [.word "Object",.dot] ts then return ← builtin x t
  if let some t := take [.word "delete",.word x] ts then
    let (k,t) ← member t
    return (.erase k false,t)
  if let some t := take [.lp] ts then
    let (k,t) ← stringKey t
    return (.has k,← take [.word "in",.word x,.rp] t)
  let (k,t) ← member (← take [.word x] ts)
  if let some tail := take [.eq] t then
    let (v,rest) ← literal tail
    return (.set k v false,rest)
  return (.get k,t)

def expression (p : Plan) (ts : Tokens) : Option (Expr × Tokens) := do
  if let some (op,t) := operation p.proxy ts then return (.invoke op,t)
  if let some x := p.binding then
    if let some t := take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,
        .word x,.comma] ts then
      let (k,t) ← stringKey t
      return (.ownTarget k,← take [.rp] t)
  let (x,t) ← name ts
  if p.register.binding == some x then return (.tracked,t)
  if let some t := take [.dot] t then
    let (prop,rest) ← word t
    return (.member x (.named prop),rest)
  let ⟨.number i,_⟩ :: t ← take [.lb] t | none
  return (.member x (.index i),← take [.rb] t)

def command (p : Plan) (ts : Tokens) : Option (Command × Tokens) := do
  if let some x := p.binding then
    if let some (cs,t) := edit x none ts then return (.update cs,t)
  if let some x := p.other then
    if let some t := take [.word "Object",.dot,.word "preventExtensions",.lp,
        .word x,.rp,.semi] ts then return (.preventOther,t)
  if let some (x,t) := init ts then
    guard (distinct (some x :: p.declarations))
    let (op,t) ← operation p.proxy t
    return (.save x op,← take [.semi] t)
  let t ← take [.word "assert"] ts
  if let some tail := take [.dot,.word "throws",.lp,.word "TypeError",.comma,
      .word "function",.lp,.rp,.lc] t then
    let (op,t) ← operation p.proxy tail
    return (.observe (.invoke op) .typeError,← take [.semi,.rc,.rp,.semi] t)
  if let some tail := take [.dot,.word "sameValue",.lp] t then
    let (e,t) ← expression p tail
    let (v,t) ← literal (← take [.comma] t)
    return (.observe e (.same v),← take [.rp,.semi] t)
  let (e,t) ← expression p (← take [.lp] t)
  return (.observe e .truth,← take [.rp,.semi] t)

def commands (p : Plan) : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,t) ← command p ts
    return c :: (← commands p n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,t) ← Read.plan ts
  return ⟨p,← Read.commands p 32 t⟩
end JsProof.Test262.ProxyEffects
