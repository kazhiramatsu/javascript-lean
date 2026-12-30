import Test262PromiseDictionaryCallbacksRead
import Test262PromiseDictionaryLedger

/-!
Every thenable is allocated separately. Its then method carries the original body or the value captured by the replacement resolver. Boxing and arbitrary target objects are outside this grammar. No callback can read these allocations except through its explicit argument or the saved error identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryCallbacks
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
open GeneratorMeta (fn functionProto)
open PromiseDictionaryLedger (Event Signal)

def native : ObjectId := 3
def thrower : ObjectId := 4
def constructor : ObjectId := 5
def resolve : ObjectId := 6
def errorId : ObjectId := 7
def input : ObjectId := 8
def r := key "resolve"
def thenKey := key "then"
def plain : Object := {prototype:=some 0}

def Body.poisoned : Body → Bool
  | .delegated _ => true
  | .inline .. => false

def setup (body : Body) : Store :=
  let base := (fn functionProto "Promise" 1).put r
    (.data (.object (if body.poisoned then thrower else native)) true false true)
  let ctor := (fn functionProto "Constructor" 1).put r (.fresh (.object resolve))
  ⟨[{},plain,base,fn functionProto "resolve" 1,fn functionProto "thrower" 1,
    ctor,fn functionProto "" 1,plain,plain],()⟩

def Program.env (p : Program) : PromiseDictionary.Check.Env :=
  if p.savedError then [("error",.object errorId)] else []

structure Plan where
  heap : Store
  methods : List (ObjectId × List Statement) := []
  calls : List V := []
  events : List Event := []
  saved : Option Nat := none
  index : Nat := 0
  deriving Repr

def create (s : Plan) (both : Bool) (actions : List Statement) : ObjectId × Plan :=
  let (f,h) := s.heap.allocate (fn functionProto "then" (if both then 2 else 1))
  let (id,t) := h.allocate (plain.put thenKey (.fresh (.object f)))
  (id,{s with heap:=t,methods:=(f,actions)::s.methods})

def field (s : Plan) (k : Key) (v : V) : Option Plan := do
  let o ← s.heap.node input
  guard (o.own k).isNone
  return {s with heap:=s.heap.setNode input (o.put k (.fresh v))}

def install (s : Plan) : List Entry → Option Plan
  | [] => some s
  | x::xs => do
    let (id,s) := create s x.both x.actions
    install (← field s (key x.name) (.object id)) xs

def source (b : Body) : Option Plan := do
  let s : Plan := {heap:=setup b}
  match b with
  | .delegated x =>
    let s ← field s (key "first") (num x.left)
    field s (key "second") (num x.right)
  | .inline entries _ => install s entries

def resolveAs (s : Plan) (b : Body) (f receiver : ObjectId) (v : V) : Option (ObjectId × Plan) := do
  guard (f = resolve ∧ receiver = constructor)
  match b with
  | .delegated _ =>
    let .primitive d := v | none
    let s := {s with calls:=s.calls ++ [v]}
    return create s false [.call .fulfill (.literal d) none]
  | .inline .. =>
    let .object id := v | none
    return (id,s)

def expression (s : Plan) (saved : Bool) : Expr → Option (V × Plan)
  | .literal d => some (.primitive d,s)
  | .savedError => if saved then some (.object errorId,s) else none
  | .freshError =>
    let (id,t) := s.heap.allocate plain
    some (.object id,{s with heap:=t})

def select (s : Plan) : Target → Option (Nat × Bool)
  | .fulfill => some (s.index,false)
  | .reject => some (s.index,true)
  | .previous => s.saved.map (fun i => (i,false))

def statements (saved : Bool) (s : Plan) : List Statement → Option Plan
  | [] => some s
  | .save::rest => statements saved {s with saved:=some s.index} rest
  | .call target arg expected::rest => do
    let (i,b) ← select s target
    let (v,s) ← expression s saved arg
    -- Every accepted invocation is proved silent below. An ignored
    -- duplicate also returns undefined, even after the first notification.
    if let some d := expected then guard (Properties.same .undef (.primitive d))
    statements saved {s with events:=s.events ++ [.call i b v]} rest

def read (h : Store) (id : ObjectId) (name : Key) : Option V := do
  let o ← h.node id
  let some (.data v ..) := o.own name | none
  return v

def invoke (p : Program) (f : ObjectId) (s : Plan) (name : Key) : Option Plan := do
  let o ← s.heap.node input
  let some desc := o.own name | none
  guard desc.enumerable
  let v ← read s.heap input name
  let (receiver,t) ← resolveAs s p.body f constructor v
  let .object thenId ← read t.heap receiver thenKey | none
  let code ← PromiseMethod.lookup thenId t.methods
  let u ← statements p.savedError {t with events:=t.events ++ [.add name]} code
  return {u with index:=s.index+1}

def enumerate (p : Program) (f : ObjectId) (s : Plan) : List Key → Option Plan
  | [] => some s
  | k::ks => do enumerate p f (← invoke p f s k) ks

def prepare (p : Program) : Option Plan := do
  let s ← source p.body
  let .object f ← read s.heap constructor r | none
  let o ← s.heap.node input
  enumerate p f s o.ownKeys

theorem poison_isolated (controls : Relay) :
    let h := setup (.delegated controls)
    read h 2 r = some (.object thrower) ∧
    read h constructor r = some (.object resolve) ∧ resolve ≠ thrower :=
  ⟨rfl,rfl,by decide⟩

theorem receiver_mismatch {s : Plan} {b : Body} {f receiver : ObjectId} {v : V}
    (ne : receiver ≠ constructor) : resolveAs s b f receiver v = none := by
  have no : ¬(f = resolve ∧ receiver = constructor) := fun h => ne h.2
  unfold resolveAs
  unfold guard
  rw [ite_eq_right no]
  rfl
end JsProof.Test262.PromiseDictionaryCallbacks
