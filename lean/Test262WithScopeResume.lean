import Test262WithScopeMachine

/-!
A for-in step uses ordinary string keys in property creation order.
The profile rejects continuing after a structural change on the target.
A break or throw need not request another key.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def enumerate (s : World) (k : Stack) (loop : Loop) : List String → Next
  | [] => deliver s k .normal
  | x::more => do
    let ref ← s.resolve loop.name loop.ctx.scopes
    let t ← s.store (str x) (some ref)
    beginStmt t (.enumerating loop more::k) loop.ctx loop.body

def startLoop (s : World) (k : Stack) (ctx : Context) (x y : String) (body : Stmt) :
    Next := do
  let id ← s.object ctx y
  let ⟨.ordinary,cells,version⟩ ← s.record id | none
  enumerate s k ⟨ctx,x,id,version,body⟩ (Cells.names cells)

def resumeLoop (s : World) (k : Stack) (loop : Loop) (keys : List String) : Exit → Next
  | .broken => deliver s k .normal
  | .normal => do
    let obj ← s.record loop.obj
    guard (obj.version == loop.version)
    enumerate s k loop keys
  | e => deliver s k e

def callResult (created : Option ObjectId) (v : V) : V :=
  match created, v with
  | none,_ | _,.object _ => v
  | some i,_ => .object i

def finish (s : World) (k : Stack) (r : Option Reference)
    (created : Option ObjectId) (v : V) : Next := do
  let t ← s.store (callResult created v) r
  deliver t k .normal

def callExit (s : World) (k : Stack) (dest : Option Reference)
    (created : Option ObjectId) : Exit → Next
  | .normal => finish s k dest created .undef
  | .returned v => finish s k dest created v
  | .raised v => deliver s k (.raised v)
  | .broken => none

def handle (s : World) (k : Stack) (ctx : Context) (x : String) (handler : Stmt) :
    Exit → Next
  | .raised v =>
    let (i,t) := s.fresh {role := .caught,cells := [⟨x,v,false⟩]}
    beginStmt (t.event (.caught v)) k {ctx with scopes := i::ctx.scopes} handler
  | e => deliver s k e

def resume (s : World) (e : Exit) : Stack → Next
  | [] => none
  | .next ctx b::rest => match e with
    | .normal => beginStmt s rest ctx b
    | _ => deliver s rest e
  | .handler ctx x b::rest => handle s rest ctx x b e
  | .once::rest => match e with
    | .broken => deliver s rest .normal
    | _ => deliver s rest e
  | .enumerating loop keys::rest => resumeLoop s rest loop keys e
  | .call dest created::rest => callExit s rest dest created e
end JsProof.Test262.WithScope
