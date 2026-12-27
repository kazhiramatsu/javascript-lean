import Test262WithScopeTerms
import Test262ProxyWithState

/-!
The projected store keeps insertion order and configurability of ordinary
data properties. Bindings in lexical records and in the global object
have distinct owners. Global user slots and lexical slots do not alias.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
structure Cell where
  name : String
  value : V
  configurable : Bool
  deriving Repr

abbrev Cells := List Cell

namespace Cells
def find : Cells → String → Option Cell
  | [],_ => none
  | e::es,x => if e.name == x then some e else find es x

def read (xs : Cells) (x : String) : Option V :=
  (Cells.find xs x).map Cell.value

def put : Cells → String → V → Cells
  | [],x,v => [⟨x,v,true⟩]
  | e::es,x,v =>
    if e.name == x then {e with value := v}::es else e::put es x v

def erase : Cells → String → Cells
  | [],_ => []
  | e::es,x => if e.name == x then es else e::erase es x

def reserve : Cells → List String → Cells
  | xs,[] => xs
  | xs,x::more =>
    let ys := if (Cells.find xs x).isSome then xs else ⟨x,.undef,false⟩::xs
    reserve ys more

def names (xs : Cells) : List String := xs.map Cell.name

end Cells

inductive Role where
  | global | ordinary | localVars | caught | selfName
  deriving Repr, DecidableEq

structure Record where
  role : Role
  cells : Cells := []
  version : Nat := 0
  deriving Repr

abbrev Chain := List ObjectId

structure Context where
  scopes : Chain := []
  receiver : ObjectId := 0
  deriving Repr

structure Closure where
  body : Stmt
  scopes : Chain
  deriving Repr

inductive Event where
  | enter (obj : ObjectId)
  | invoke (fn receiver : ObjectId) (construct : Bool)
  | remove (obj : Option ObjectId) (x : String) (success : Bool)
  | caught (v : V)
  | check (v w : V) (strictEquality expected : Bool)
  | missing (x : String)
  deriving Repr

structure World where
  next : Nat := 6
  global : Cells := []
  heap : List (ObjectId × Record) := []
  functions : List (ObjectId × Closure) := []
  trace : List Event := []
  deriving Repr

namespace World

def event (s : World) (e : Event) : World := {s with trace := e::s.trace}

def record (s : World) (i : ObjectId) : Option Record :=
  if i == 0 then some ⟨.global,s.global,0⟩ else ProxyWith.find i s.heap

def update : List (ObjectId × Record) → ObjectId → Record → List (ObjectId × Record)
  | [],_,_ => []
  | p::ps,i,r => if p.1 == i then (i,r)::ps else p::update ps i r

def replace (s : World) (i : ObjectId) (r : Record) : World :=
  if i == 0 then {s with global := r.cells}
  else {s with heap := update s.heap i r}

def fresh (s : World) (r : Record) : ObjectId × World :=
  (s.next,{s with next := s.next+1,heap := (s.next,r)::s.heap})

def close (s : World) (scopes : Chain) (body : Stmt) : ObjectId × World :=
  (s.next,{s with next := s.next+1,functions := (s.next,⟨body,scopes⟩)::s.functions})

def ordinary (s : World) (i : ObjectId) : Option Cells := do
  let ⟨.ordinary,cells,_⟩ ← s.record i | none
  return cells

def field (s : World) (i : ObjectId) (x : String) : Option V := do
  let r ← s.record i
  if let some v := Cells.read r.cells x then return v
  if i == 0 then return ← builtin x
  none

def write (s : World) (i : ObjectId) (x : String) (v : V) : Option World := do
  let r ← s.record i
  guard (decide (r.role ≠ Role.selfName))
  guard (i != 0 || (builtin x).isNone)
  let version := if (Cells.find r.cells x).isSome then r.version else r.version+1
  return s.replace i {r with cells := Cells.put r.cells x v, version}

end World
end JsProof.Test262.WithScope
