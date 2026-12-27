import Test262ProxyOriginTerms

/-!
Resolve the target, handler and constructor bindings before reading observations.
A string passed to a foreign eval must decode to one closed expression.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word name Reader)

def init (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← name (← take [.word "var"] ts)
  return (x,← take [.eq] t)

def reserve (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← name (← take [.word "var"] ts)
  return (x,← take [.semi] t)

def realm (ts : Tokens) : Option Tokens :=
  take [.word "$262",.dot,.word "createRealm",.lp,.rp,.dot,.word "global"] ts

def origin (ts : Tokens) : Option (Origin × Tokens) := do
  let (x,t) ← init ts
  let t ← realm t
  if let some rest := take [.semi] t then return (.constructor x true,rest)
  return (.constructor x false,← take [.dot,.word "Proxy",.semi] t)

def varTarget (ts : Tokens) : Option ((String × Target) × Tokens) := do
  if let some t := take [.word "function"] ts then
    let (x,t) ← name t
    return ((x,.callable .empty),← take [.lp,.rp,.lc,.rc] t)
  let (x,t) ← init ts
  let (obj,t) ← target t
  return ((x,obj),← take [.semi] t)

def varHandler (save : Option String) (ts : Tokens) : Option ((String × Handler) × Tokens) := do
  let (x,t) ← init ts
  let (h,t) ← handler save t
  return ((x,h),← take [.semi] t)

def defineTail (t : Tokens) : Option ((Key × Fields) × Tokens) := do
  let (k,t) ← stringKey (← take [.comma] t)
  let (d,t) ← descriptor (← take [.comma] t)
  return ((k,d),← take [.rp] t)

def edit (x : String) (ts : Tokens) : Option (Change × Tokens) := do
  let t ← take [.word "Object",.dot] ts
  if let some rest := take [.word "preventExtensions",.lp,.word x,.rp,.semi] t then
    return (.prevent,rest)
  let ((k,d),t) ← defineTail (← take [.word "defineProperty",.lp,.word x] t)
  return (.define k d,← take [.semi] t)

def initial : Nat → Option String → Tokens → List Change × Tokens
  | fuel+1,some x,ts =>
    match edit x ts with
    | some (c,rest) =>
      let (cs,t) := initial fuel (some x) rest
      (c::cs,t)
    | none => ([],ts)
  | _,_,ts => ([],ts)

def decoded (s : Text) : Option Handler := do
  guard (s.all (fun u => u < 128))
  let ts ← Runtime.Lex.scan false (s.length + 1) false (s.map Char.ofNat)
  let t ← take [.word "new",.word "Proxy",.lp,.word "function",.lp,.rp,.lc,.rc,.comma] ts
  let (h,t) ← handler none t
  let [] ← take [.rp] t | none
  match h with
  | .method .apply (.actual _) | .method .construct (.actual _) => return h
  | _ => none

def dynamic (ts : Tokens) : Option (Plan × Tokens) := do
  let (x,t) ← init ts
  let ⟨.str s,_⟩ :: t ← take [.dot,.word "eval",.lp] (← realm t) | none
  let h ← decoded s
  let p : Plan := ⟨.evaluated,none,.callable .empty,none,[],x,false,h⟩
  return (p,← take [.rp,.semi] t)

def proxyCtor : Origin → Tokens → Option Tokens
  | .constructor x true,t => take [.word x,.dot,.word "Proxy"] t
  | .constructor x false,t => take [.word x] t
  | .current,t => take [.word "Proxy"] t
  | .evaluated,_ => none

def alias {α : Type} (read : Reader α) (prior : Option (String × α)) (t : Tokens) :
    Option (α × Tokens) := do
  match prior with
  | none => read t
  | some (x,v) => return (v,← take [.word x] t)

def distinct : List (Option String) → Bool
  | [] => true
  | none :: xs => distinct xs
  | some x :: xs => !(xs.any fun y => y == some x) && distinct xs

def plan (ts : Tokens) : Option (Plan × Tokens) := do
  if let some p := dynamic ts then return p
  let (orig,t) := (origin ts).getD (.current,ts)
  let (capture,t) := match reserve t with
    | some (x,tail) => (some x,tail)
    | none => (none,t)
  let (obj,t) := match varTarget t with
    | some (pair,tail) => (some pair,tail)
    | none => (none,t)
  let (edits,t) := initial 6 (obj.map Prod.fst) t
  let (saved,t) := match varHandler capture t with
    | some (pair,tail) => (some pair,tail)
    | none => (none,t)
  let (p,t) ← init t
  let sourceName := match orig with
    | .constructor x _ => some x
    | _ => none
  guard (distinct [sourceName,capture,obj.map Prod.fst,saved.map Prod.fst,some p])
  let (rev,t) ← match take [.word "new"] t with
    | some tail => do pure (false,← take [.lp] (← proxyCtor orig tail))
    | none => do pure (true,← take [.dot,.word "revocable",.lp] (← proxyCtor orig t))
  let (base,t) ← alias target obj t
  let (h,t) ← alias (handler capture) saved (← take [.comma] t)
  return (⟨orig,capture,base,obj.map Prod.fst,edits,p,rev,h⟩,← take [.rp,.semi] t)
end Read
end JsProof.Test262.ProxyOrigin
