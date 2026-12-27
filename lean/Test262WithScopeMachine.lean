import Test262WithScopeReference

/-!
Normal steps, caught throws, function returns and unlabeled breaks use
explicit continuations. Each continuation restores its lexical context
without discarding writes committed to the store.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Exit where
  | normal
  | broken
  | raised (v : V)
  | returned (v : V)
  deriving Repr

structure Loop where
  ctx : Context
  name : String
  obj : ObjectId
  version : Nat
  body : Stmt
  deriving Repr

inductive Frame where
  | next (ctx : Context) (stmt : Stmt)
  | handler (ctx : Context) (name : String) (code : Stmt)
  | once
  | enumerating (loop : Loop) (keys : List String)
  | call (dest : Option Reference) (constructed : Option ObjectId)
  deriving Repr

abbrev Stack := List Frame

inductive Control where
  | run (ctx : Context) (stmt : Stmt)
  | signal (completion : Exit)
  deriving Repr

structure Machine where
  state : World
  stack : Stack
  control : Control
  deriving Repr

abbrev Next := Option Machine

def deliver (s : World) (k : Stack) (e : Exit) : Next :=
  some ⟨s,k,.signal e⟩

def beginStmt (s : World) (k : Stack) (ctx : Context) (b : Stmt) : Next :=
  some ⟨s,k,.run ctx b⟩

-- Identifier calls use WithBaseObject only for a reference whose base
-- is an object environment. An unqualified bare call is sloppy.
def receiver (s : World) (r : Reference) : Option ObjectId := do
  let i ← r.owner
  let obj ← s.record i
  return if obj.role = .ordinary then i else 0

def allocateThis (s : World) (thisId : ObjectId) (ctor : Bool) : ObjectId × World :=
  if ctor then s.fresh {role := .ordinary} else (thisId,s)

def activate (s : World) (k : Stack) (dest : Option Reference)
    (fn thisId : ObjectId) (ctor : Bool) : Next := do
  let closure ← ProxyWith.find fn s.functions
  let (thisId,t) := allocateThis s thisId ctor
  let cells := Cells.reserve [] closure.body.vars
  let (i,t) := t.fresh {role := .localVars,cells}
  let ctx : Context := ⟨i::closure.scopes,thisId⟩
  let stack := Frame.call dest (if ctor then some thisId else none) :: k
  beginStmt (t.event (.invoke fn thisId ctor)) stack ctx closure.body

def namedCall (s : World) (k : Stack) (ctx : Context)
    (dest : Sink) (ctor : Bool) (x : String) : Next := do
  let sink ← s.target ctx dest
  let r ← s.resolve x ctx.scopes
  let .object id ← s.field (← r.owner) x | none
  activate s k sink id (← receiver s r) ctor

def immediate (s : World) (ctx : Context) (label : Option String) (body : Stmt) :
    ObjectId × World :=
  match label with
  | none => s.close ctx.scopes body
  | some x =>
    let cells : Cells := [⟨x,.object (s.next+1),false⟩]
    let (i,t) := s.fresh {role := .selfName,cells}
    t.close (i::ctx.scopes) body

def hoist : World → List (String × Stmt) → Option World
  | s,[] => some s
  | s,(x,body)::more => do
    let (id,t) := s.close [] body
    let u ← t.write 0 x (.object id)
    hoist u more

def Program.initial (p : Program) : Option Machine := do
  let s ← hoist {global := Cells.reserve [] p.code.vars} p.code.functions
  return ⟨s,[],.run {} p.code⟩
end JsProof.Test262.WithScope
