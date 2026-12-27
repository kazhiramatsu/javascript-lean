import Test262BindingDirect

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring

/-!
The sole method is statically known. The call must address that method
on the same object, or on the exact class or a fresh instance according
to the static flag. A private method needs a getter with matching
placement, a this receiver, and the exact private identifier. All of
these checks are performed over tokens from the original source.
-/
namespace Read

structure Callee where
  site : Site
  owner : String
  member : Option String := none
  privateKey : Option String := none
  trailingSemi : Bool := true

def ordinary (name : String) (gen statement : Bool) : Callee :=
  {site := .fn (if gen then .generator else .ordinary), owner := name,
   trailingSemi := !statement}

def staticFlag : Reader Bool
  | ⟨.word "static",_⟩ :: ts => some (true,ts)
  | ts => some (false,ts)

def member (name : String) (isClass stmt : Bool) (ts : Tokens) : Option (Callee × Tokens) := do
  let (isStatic,ts) ← if isClass then staticFlag ts else some (false,ts)
  let (gen, ⟨.word keyName,_⟩ :: rest) ← star ts | none
  let (priv,publicName) := match bytes keyName with
    | '#' :: rest => (true,String.ofList rest)
    | _ => (false,keyName)
  guard (isClass || !priv)
  guard (identifier publicName && fieldName publicName && publicName != "prototype")
  let site := if isClass then Site.classMethod isStatic priv gen else .objectMethod gen name publicName
  let k := if priv then some keyName else none
  return ({
    site,owner := name,member := some publicName,privateKey := k,
    trailingSemi := !stmt},rest)

def className (x : String) : Bool :=
  variableName x || ((bytes x).length == 1 && identifier x && x != "$")

def assigned (x : String) : Reader Callee
  | ⟨.word "class",_⟩ :: ⟨.lc,_⟩ :: rest =>
    if className x then member x true false rest else none
  | ⟨.lc,_⟩ :: rest => if variableName x then member x false false rest else none
  | ⟨.word "function",_⟩ :: ts => do
    guard (variableName x)
    let (gen,rest) ← star ts
    return (ordinary x gen false,rest)
  | ts => do
    guard (variableName x)
    return ({site := .fn .arrow,owner := x},ts)

def callee : Reader Callee
  | ⟨.word "class",_⟩ :: ⟨.word x,_⟩ :: ⟨.lc,_⟩ :: ts =>
    if className x then member x true true ts else none
  | ⟨.word "function",_⟩ :: ts => do
    let (gen,more) ← star ts
    let (x,rest) ← variableId more
    return (ordinary x gen true,rest)
  | ⟨.word "var",_⟩ :: ⟨.word x,_⟩ :: ⟨.semi,_⟩ :: ts => do
    assigned x (← take [.word x,.eq] ts)
  | ⟨.word "var",_⟩ :: ⟨.word x,_⟩ :: ⟨.eq,_⟩ :: ts => assigned x ts
  | _ => none

def accessor (fn : Callee) (ts : Tokens) : Option Tokens := do
  let some key := fn.privateKey | return ts
  let some name := fn.member | none
  let .classMethod isStatic true _ := fn.site | none
  let ts ← if isStatic then take [.word "static"] ts else some ts
  let t@⟨_,false⟩ :: rest ← take [.word "get",.word name,.lp,.rp,.lc,.word "return"] ts | none
  take [.word "this",.dot,.word key,.semi,.rc] (t :: rest)

def parameters (fn : Callee) (ts : Tokens) : Option ((Parsed × List Test) × Tokens) := do
  let ⟨.lp,_⟩ :: params := ts | none
  let (info,more) ← pattern params
  let (info,⟨.rp,_⟩ :: ts) ← fallback info more | none
  let ts ← (match fn.site with
    | .fn .arrow => do
      let ⟨.arrow,false⟩ :: tail := ts | none
      return tail
    | _ => some ts)
  let (body,ts) ← block ts
  let ts ← accessor fn ts
  let ts ← if fn.member.isSome then take [.rc] ts else some ts
  let ts ← if fn.trailingSemi then take [.semi] ts else some (optSemi ts)
  return ((info,body),ts)

def newInstance (fn : Callee) := take [.word "new",.word fn.owner,.lp,.rp]

def namedReceiver (fn : Callee) (ts : Tokens) : Option (Option String × Tokens) := do
  let .classMethod false .. := fn.site | return (none,ts)
  let ⟨.word "var",_⟩ :: rest := ts | return (none,ts)
  let (x,⟨.eq,_⟩ :: tail) ← variableId rest | none
  guard (x != fn.owner)
  let ⟨.semi,_⟩ :: tail ← newInstance fn tail | none
  return (some x,tail)

def receiver (fn : Callee) (instanceName : Option String) (ts : Tokens) : Option Tokens := do
  let ts ← (match fn.site with
    | .classMethod false .. =>
      match instanceName with
      | some x => take [.word x] ts
      | none => newInstance fn ts
    | _ => take [.word fn.owner] ts)
  match fn.member with
  | none => return ts
  | some x => take [.dot,.word x] ts

def argument : Reader Expr
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ts => some (.atom (.const .undef),ts)
  | ⟨.lp,_⟩ :: ts => do
    let (v,⟨.rp,_⟩ :: rest) ← expr ts | none
    return (v,rest)
  | _ => none

def invocation (setup : List Setup) (ts : Tokens) : Option Program := do
  let (fn,ts) ← callee ts
  let (((pat,names),body),ts) ← parameters fn ts
  let (instanceName,ts) ← namedReceiver fn ts
  let (e,ts) := outer ts
  let ts ← receiver fn instanceName ts
  let (arg,ts) ← argument ts
  let next := take [.dot,.word "next",.lp,.rp] ts
  guard (next.isNone || fn.site.generator)
  let rest ← take [.semi] (next.getD ts)
  let after ← finish e rest
  return {
    setup, site := fn.site, pattern := pat, names, argument := arg,
    body, resume := next.isSome, expected := e, after,
    reserved := fn.owner :: instanceName.toList }

end Read

def parse (ts : Tokens) : Option Program := do
  let (preludeSteps,rest) ← Read.setup (ts.length + 1) ts
  Read.direct preludeSteps rest <|> Read.invocation preludeSteps rest

end JsProof.Test262.Destructuring
