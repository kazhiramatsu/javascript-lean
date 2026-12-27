import Test262ProxyCallStore

/-!
Trap execution has an independent local frame. Formal bindings shadow globals.
The this argument is supplied by the internal method. Ordinary reads cannot
invoke another proxy, a getter or an inherited method.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCall
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def fromKey : Key → V
  | .symbol i => .symbol i
  | .string s => .primitive (.text s)

def toKey : V → Option Key
  | .symbol i => some (.symbol i)
  | .primitive (.text s) => some (.string s)
  | _ => none

def Link.resolve (s : StoreState) : Link → Option Key
  | .fixed k => some k
  | .computed x => do toKey (← lookup s.vars x)

def Keys.collect (which : Keys) (obj : Object) (keys : List Key) : List Key :=
  keys.filter fun k =>
    match which,k with
    | .names,.string _ | .symbols,.symbol _ => true
    | .enumerable,.string _ => (obj.own k).any Descriptor.enumerable
    | _,_ => false

structure Frame where
  store : StoreState
  self : Option V := none
  locals : Env := []
  deriving Repr

namespace Frame

def resolve (f : Frame) (x : String) : Option V :=
  match lookup f.locals x with
  | some v => some v
  | none => lookup f.store.vars x

def owner (f : Frame) (x : String) : Option ObjectId := do
  let .object i ← f.resolve x | none
  return i

def target (f : Frame) (x : String) : Option Object := do
  let i ← f.owner x
  guard (i == f.store.target)
  f.store.ordinary i

def evaluate (f : Frame) : Term → Option V
  | .value v => some v
  | .binding x => f.resolve x
  | .self => f.self
  | .own x k => do
    let o ← f.store.data (← f.owner x)
    let .data v .. ← o.own k | none
    return v
  | .count x => do
    let o ← f.store.data (← f.owner x)
    return num (Keys.collect .enumerable o o.ownKeys).length

def operands (f : Frame) : List Term → Option (List V)
  | [] => some []
  | v::rest => do return (← f.evaluate v)::(← f.operands rest)

end Frame

inductive Event where
  | call (m : Method) (self : V) (actuals : List V)
  | same (v : V)
  | truth
  deriving Repr

def Event.observation : Event → Bool
  | .call .. => false
  | _ => true

def compareValues (left right : V) : Option Event :=
  if left = right then some (.same left) else none

def observe (f : Frame) : Expect → Option Event
  | .same a b => do compareValues (← f.evaluate a) (← f.evaluate b)
  | .truth a => do
    guard (decide ((← f.evaluate a) = flag true))
    return .truth

inductive Verified (f : Frame) : Expect → Event → Prop where
  | same : f.evaluate a = some v → f.evaluate b = some v → Verified f (.same a b) (.same v)
  | truth : f.evaluate a = some (flag true) → Verified f (.truth a) .truth

theorem observe_iff {f a e} : observe f a = some e ↔ Verified f a e := by
  constructor
  · intro ok
    cases a with
    | same a b =>
      rw [observe] at ok
      obtain ⟨x,hx,ok⟩ := unpack ok
      obtain ⟨y,hy,ok⟩ := unpack ok
      rw [compareValues] at ok
      by_cases eq : x = y
      · subst y; rw [ite_eq_left rfl] at ok; cases ok; exact .same hx hy
      · rw [ite_eq_right eq] at ok; cases ok
    | truth a =>
      rw [observe] at ok
      obtain ⟨x,hx,ok⟩ := unpack ok
      obtain ⟨u,hit,ok⟩ := unpack ok
      have yes : x = flag true := of_decide_eq_true (guarded hit)
      cases ok; subst x; exact .truth hx
  · intro ok
    cases ok with
    | same hx hy =>
      rw [observe]; refine repack hx ?_; refine repack hy ?_
      rw [compareValues,ite_eq_left rfl]
    | truth hx => rw [observe]; refine repack hx ?_; rfl

def bindParams : List String → List V → Env
  | [],_ => []
  | x::xs,[] => (x,.undef)::bindParams xs []
  | x::xs,v::vs => (x,v)::bindParams xs vs

def hoist : Env → List Inner → Option Env
  | env,[] => some env
  | env,.bind x _::rest => do hoist (← bind env x .undef) rest
  | env,_::rest => hoist env rest

def enter (s : StoreState) (trap : Trap) (args : List V) : Option Frame := do
  let env ← hoist (bindParams trap.params args) trap.work
  return ⟨s,some (.object s.handler),env⟩

def topLevel (s : StoreState) : Frame := {store := s}
end JsProof.Test262.ProxyCall
