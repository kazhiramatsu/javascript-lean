import Test262FunctionMetadataHeap

/-!
Function creation, own method installation and base class construction.
The class constructor and prototype are separate receivers. A static
method named name or length supersedes the constructor's original slot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionMetadata
open Values Objects

def Role.slot (id : ObjectId) (enumerable : Bool) : Role → Descriptor
  | .data => .data (.object id) true enumerable true
  | .getter => .accessor (some id) none enumerable true
  | .setter => .accessor none (some id) enumerable true

def link (s : State) (owner : ObjectId) (k : Key) (d : Descriptor) : Option State := do
  let o ← s.h.node owner
  return {s with h := s.h.setNode owner (o.put k d)}

def constructor (s : State) (f : FunctionValue) (hint : Text) :
    Option (ObjectId × ObjectId × State) := do
  let (id,next) := f.allocate s hint .data
  let (proto,both) := next.allocate
    {properties := [(key "constructor",.data (.object id) true false true)]}
  let done ← link both id (key "prototype") (.data (.object proto) false false false)
  return (id,proto,done)

def instantiate (s : State) (f : FunctionValue) (hint : Text) (role : Role) :
    Option (ObjectId × State) := do
  if f.kind == .classValue then
    guard (role == .data)
    let (id,_,next) ← constructor s f hint
    return (id,next)
  return f.allocate s hint role

structure Hosts where
  base : ObjectId
  ctor : Option ObjectId

def Hosts.select (hosts : Hosts) (isStatic : Bool) : Option ObjectId :=
  if isStatic then hosts.ctor else some hosts.base

def available (staticSide : Bool) (o : Object) (k : Key) : Bool :=
  match o.own k with
  | none => true
  | some (.data (.primitive _) false false true) =>
    staticSide && (k == key "name" || k == key "length")
  | _ => false

def Member.install (m : Member) (hosts : Hosts) (s : State) : Option State := do
  let target ← hosts.select m.isStatic
  let resolved ← m.label.resolve s
  let (id,after) ← instantiate s m.function resolved.display m.role
  let o ← after.h.node target
  guard (available m.isStatic o resolved.key)
  let desc := m.role.slot id hosts.ctor.isNone
  return {after with h := after.h.setNode target (o.put resolved.key desc)}

def installAll (hosts : Hosts) (s : State) : List Member → Option State
  | [] => some s
  | m::tail => do installAll hosts (← m.install hosts s) tail

def Creation.eval (s : State) (hint : Text) : Creation → Option (JSVal × State)
  | .symbol desc => some (s.symbol desc)
  | .function f => do
    let (id,next) ← instantiate s f hint .data
    return (.object id,next)
  | .object members => do
    let (id,next) := s.allocate {}
    let after ← installAll ⟨id,none⟩ next members
    return (.object id,{after with plain := id::after.plain})
  | .classObject name params members => do
    -- An explicit class binding shadows an outer Symbol while keys are evaluated.
    if let some x := name then guard (!(members.any (fun m => m.label == .computed x)))
    let f : FunctionValue := ⟨.classValue,name,params,true⟩
    let (id,proto,ready) ← constructor s f hint
    let after ← installAll ⟨proto,some id⟩ ready members
    return (.object id,after)

theorem installed {m hosts s next} (ok : Member.install m hosts s = some next) :
    ∃ (target : ObjectId) (label : Resolved) (id : ObjectId) (after : State) (o ready : Object),
      hosts.select m.isStatic = some target ∧ m.label.resolve s = some label ∧
      instantiate s m.function label.display m.role = some (id,after) ∧
      after.h.node target = some o ∧
      next.h.node target = some ready ∧
      ready.own label.key = some (m.role.slot id hosts.ctor.isNone) := by
  rw [Member.install] at ok
  obtain ⟨target,site,ok⟩ := splitBind ok
  obtain ⟨label,keyFound,ok⟩ := splitBind ok
  obtain ⟨⟨id,after⟩,fresh,ok⟩ := splitBind ok
  obtain ⟨o,node,ok⟩ := splitBind ok
  obtain ⟨_,_,ok⟩ := splitBind ok
  cases ok
  exact ⟨target,label,id,after,o,_,site,keyFound,fresh,node,
    Heap.node_setNode node _,Object.own_put o label.key _⟩

inductive Installed (hosts : Hosts) : State → List Member → State → Prop where
  | empty : Installed hosts s [] s
  | next {m : Member} : m.install hosts s = some mid → Installed hosts mid rest final →
      Installed hosts s (m::rest) final

theorem installedAll {hosts s items final} (ok : installAll hosts s items = some final) :
    Installed hosts s items final := by
  induction items generalizing s with
  | nil => cases ok; exact .empty
  | cons m rest ih =>
    rw [installAll] at ok
    obtain ⟨_,first,tail⟩ := splitBind ok
    exact .next first (ih tail)
end JsProof.Test262.FunctionMetadata
