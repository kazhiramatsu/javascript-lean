import Test262WithScopeChecks

/-!
Bounded statement reader. Entering a function resets the context for
break and enables return. Function declarations are Script-only. The
bound restricts acceptance and is never an execution success signal.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take name Reader)

structure Context where
  top : Bool := false
  returning : Bool := false
  breaking : Bool := false

abbrev Block := Context → Reader Stmt

def Context.nested (c : Context) : Context := {c with top := false}
def Context.loop (c : Context) : Context := {c with top := false,breaking := true}

def body (read : Block) (t : Tokens) : Option (Stmt × Tokens) := do
  read {returning := true} (← take [.lp,.rp,.lc] t)

def eager (read : Block) (dest : Sink) (ts : Tokens) : Option (Stmt × Tokens) := do
  let t ← take [.lp,.word "function"] ts
  let (id,t) ← match name t with
    | some (x,rest) => some (some x,rest)
    | none => some (none,t)
  let (b,t) ← body read t
  return (.eager dest id b,← finish (← take [.rp,.lp,.rp] t))

def call (dest : Sink) (ts : Tokens) : Option (Stmt × Tokens) := do
  let ctor := expect (.word "new") ts
  let (x,t) ← name (ctor.getD ts)
  let args := take [.lp,.rp] t
  guard (ctor.isSome || args.isSome)
  return (.call dest ctor.isSome x,← finish (args.getD t))

def assignment (read : Block) (dest : Sink) (ts : Tokens) : Option (Stmt × Tokens) := do
  if let some rest := expect (.word "function") ts then
    let (b,t) ← body read rest
    return (.closure dest b,← finish t)
  if let some r := eager read dest ts then return r
  if let some r := call dest ts then return r
  let (v,t) ← rhs ts
  return (.put dest v,← finish t)

def ordinary (read : Block) (ts : Tokens) : Option (Stmt × Tokens) := do
  if let some t := expect (.word "var") ts then
    let (x,t) ← name t
    if let some rest := expect .eq t then return ← assignment read (.initialize x) rest
    return (.declare x,← finish t)
  if let some r := eager read .discard ts then return r
  if let some r := call .discard ts then return r
  let (k,t) ← place ts
  assignment read (.store k) (← expect .eq t)
end Read
end JsProof.Test262.WithScope
