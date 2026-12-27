import Test262WithScopeStore

/-!
Resolve only identifier spellings whose inherited namespace is disjoint
from Object.prototype. The global object, declarative frames, catch
bindings and object environment records participate in order. A missing
sloppy assignment creates a configurable global.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
structure Reference where
  name : String
  owner : Option ObjectId
  deriving Repr

namespace World

def resolve (s : World) (x : String) : Chain → Option Reference
  | [] => some ⟨x,if (s.field 0 x).isSome then some 0 else none⟩
  | i::is => do
    let r ← s.record i
    if (Cells.find r.cells x).isSome then return ⟨x,some i⟩
    s.resolve x is

def read (s : World) (ctx : Context) (x : String) : Option V := do
  let r ← s.resolve x ctx.scopes
  s.field (← r.owner) x

def object (s : World) (ctx : Context) (x : String) : Option ObjectId := do
  let .object i ← s.read ctx x | none
  return i

def member (s : World) (i : ObjectId) (x : String) : Option V := do
  let r ← s.record i
  guard (decide (r.role = Role.ordinary ∨ r.role = Role.global))
  return (s.field i x).getD .undef

def atom (s : World) (ctx : Context) : Atom → Option V
  | .literal v => some v
  | .name x => s.read ctx x
  | .field x k => do s.member (← s.object ctx x) k
  | .self k => s.member ctx.receiver k

def place (s : World) (ctx : Context) : Place → Option Reference
  | .name x => s.resolve x ctx.scopes
  | .self k => some ⟨k,some ctx.receiver⟩

def target (s : World) (ctx : Context) : Sink → Option (Option Reference)
  | .discard => some none
  | .initialize x => do return some (← s.resolve x ctx.scopes)
  | .store p => do return some (← s.place ctx p)

def store (s : World) (v : V) : Option Reference → Option World
  | none => some s
  | some r => s.write (r.owner.getD 0) r.name v

def delete (s : World) (ctx : Context) (x : String) : Option (V × World) := do
  let r ← s.resolve x ctx.scopes
  let some i := r.owner | return (flag true,s.event (.remove none x true))
  let obj ← s.record i
  let c ← Cells.find obj.cells x
  if !c.configurable then return (flag false,s.event (.remove (some i) x false))
  let t := s.replace i {obj with cells := Cells.erase obj.cells x, version := obj.version+1}
  return (flag true,t.event (.remove (some i) x true))

def entries (ctx : Context) : World → Cells → Literal → Cells × World
  | s,acc,[] => (acc,s)
  | s,acc,(x,e)::more =>
    let (v,s) := match e with
      | .data v => (v,s)
      | .method v =>
        let (id,t) := s.close ctx.scopes (.leave (.literal v))
        (Objects.Value.object id,t)
    entries ctx s (acc ++ [⟨x,v,true⟩]) more

def evaluate (s : World) (ctx : Context) : Right → Option (V × World)
  | .atom a => do return (← s.atom ctx a,s)
  | .remove x => s.delete ctx x
  | .literal fields =>
    let (cells,t) := entries ctx s [] fields
    let (id,t) := t.fresh ⟨.ordinary,cells,0⟩
    some (.object id,t)

end World

def strictEqual : V → V → Bool
  | .primitive (.number a),.primitive (.number b) => a.strictEqual b
  | a,b => decide (a = b)

def Condition.run (test : Condition) (s : World) (ctx : Context) : Option (Bool × V × V) := do
  let a ← s.atom ctx test.left
  let b ← s.atom ctx test.right
  return (strictEqual a b == test.equal,a,b)
end JsProof.Test262.WithScope
