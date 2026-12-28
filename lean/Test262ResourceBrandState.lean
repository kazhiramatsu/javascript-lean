import Test262ResourceBrandRead

/-! Built-in identity, Function.prototype.call, arguments and heap
updates are recovered independently of the proposed error. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.ResourceBrand
open Objects ResourceStack ResourceBuiltin
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

def beginScript (p : Program) : Option Machine := do
  let name := alias p.k p.m
  let h ← declare (name :: p.body.filterMap Op.binding) (realm p.k)
  let (v,t) ← ResourceBuiltin.fetch p.k p.m h
  return ⟨← GlobalVar.place 2 t (key name) v,3⟩

def obtainTarget (k : Family) (m : Member) (h : World) : Option ObjectId := do
  let .object slot ← load k h 2 (alias k m) | none
  let v ← (if m = .field then load k h slot "get" else some (.object slot))
  let .object f := v | none
  guard (f = m.id k)
  guard (load k h f "call" = some (.object 23))
  return f

theorem identity {k m h f} (ok : obtainTarget k m h = some f) :
    f = m.id k ∧ Reads k h f "call" (.object 23) := by
  obtain ⟨base,_,rest⟩ := Assign.bind_some_iff.mp ok
  cases base with
  | primitive | symbol => cases rest
  | object i =>
    obtain ⟨v,_,tail⟩ := Assign.bind_some_iff.mp rest
    cases v with
    | primitive | symbol => cases tail
    | object j =>
      obtain ⟨_,eq,tail⟩ := Assign.bind_some_iff.mp tail
      obtain ⟨_,method,last⟩ := Assign.bind_some_iff.mp tail
      cases last
      exact ⟨gate.mp eq,load_iff.mp (gate.mp method)⟩

def input (k : Family) (s : Machine) : Receiver → Option (V × Machine)
  | .datum v => scalar k s v
  | .ref name => scalar k s (.variableRef name)
  | .holder => do
    guard (root k s.heap)
    return (.object 4,s)
  | .ctor => do
    guard (load k s.heap 2 k.name = some (.object 3))
    return (.object 3,s)
  | .array =>
    -- An array has no resource slots. No array internal methods
    -- are observable on the rejected receiver path.
    let (i,t) := s.heap.allocate {}
    some (.object i,{s with heap := t})
  | .fake keyText =>
    let (i,t) := s.heap.allocate plain
    let (j,u) := t.allocate plain
    let o := plain.put (.string keyText) (.fresh (.object j))
    some (.object i,{s with heap := u.setNode i o})

def setup (k : Family) (s : Machine) (dest : String) (c : Family) (arg : Bool) : Option Machine := do
  let ctorId := if c = k then 3 else 24
  let proto := if c = k then 4 else 25
  guard (load k s.heap 2 c.name = some (.object ctorId))
  let h := if arg then (makeFunction false s.heap).2 else s.heap
  guard (load k h ctorId "prototype" = some (.object proto))
  let (i,t) := Resources.create c proto h
  return {s with heap := ← GlobalVar.place 2 t (key dest) (.object i)}

def registerSymbol (k : Family) (s : Machine) : Option Machine := do
  let (v,t) ← scalar k s .symbol
  return {t with heap := ← GlobalVar.place 2 t.heap (key "s") v}

/-- Obtain the receiver *after* resolving .call on the detached
function. Function.prototype.call forwards primitives without boxing. -/
def prepare (k : Family) (m : Member) (s : Machine) (x : Receiver) : Option (V × Machine) := do
  guard (load k s.heap 2 "TypeError" = some (.object 20))
  let t := (makeFunction false s.heap).2
  let _ ← obtainTarget k m t
  input k {s with heap := t} x

theorem prepared {k m s x v u} (ok : prepare k m s x = some (v,u)) :
    let h := (makeFunction false s.heap).2
    Reads k s.heap 2 "TypeError" (.object 20) ∧
    Reads k h (m.id k) "call" (.object 23) ∧ input k {s with heap := h} x = some (v,u) := by
  obtain ⟨_,type,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨f,get,last⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨eq,reads⟩ := identity get
  subst f
  exact ⟨load_iff.mp (gate.mp type),reads,last⟩

end JsProof.Test262.ResourceBrand
