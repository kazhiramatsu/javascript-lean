import Test262FunctionScriptLengthState

/-! The executable checker does not consult any expectation before computing the actual value and all its effects. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionScriptLength
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (lengthKey infoName parent fresh capture)

def step (s : State) : Command → Option State
  | .factory ps => do
    guard s.factory.isNone
    return {s with factory:=some ps}
  | .bind declares x c => do
    guard (declares || (s.ref x).isSome)
    let (i,u) ← create s x c
    return u.bind i x
  | .save declares x => do
    guard (declares || s.desc.isSome)
    let (i,u) ← load s x
    let (j,m) ← capture u.heap i lengthKey
    return {u with heap:=m,desc:=some j}
  | .drop x => do
    let (_,m) ← probe s (.erase x)
    return m
  | .write x n => do
    let (i,u) ← load s x
    let (_,m) ← FunctionSurface.write u.heap i lengthKey (num n)
    return {u with heap:=m}
  | .define x n cfg => do
    let (i,u) ← load s x
    let m ← FunctionSurface.define 0 u.heap i lengthKey (num n) cfg
    return {u with heap:=m}
  | .test p e => do
    let (v,t) ← probe s p
    guard (Test262.Properties.same v e.val)
    return t

def Defined (m : Store) (i n : Nat) (cfg : Option Bool) (t : Store) : Prop :=
  let (id,g) := m.allocate (FunctionSurface.attributes 0 (num n) cfg)
  ∃ d r before after,
    Objects.Properties.toDescriptor FunctionSurface.hooks g 4 (.object id) = some (.normal d,r) ∧
    d.valid = true ∧ r.node i = some before ∧
    Objects.Properties.Applied before lengthKey d after ∧
    t.node i = some after ∧ t = r.setNode i after

inductive Step (s : State) : Command → State → Prop where
  | factory (single : s.factory.isNone = true) :
      Step s (.factory ps) {s with factory:=some ps}
  | bind (scope : (declares || (s.ref x).isSome) = true)
      (made : Created s x c i u) (stored : (u.bind i x).ref x = some i) :
      Step s (.bind declares x c) (u.bind i x)
  | save (scope : (declares || s.desc.isSome) = true)
      (receiver : Loaded s x i u)
      (saved : FunctionStorage.Captured u.heap i lengthKey j m) :
      Step s (.save declares x) {u with heap:=m,desc:=some j}
  | drop (del : Examined s (.erase x) v t) : Step s (.drop x) t
  | write (receiver : Loaded s x i u)
      (change : Set FunctionSurface.call u.heap i lengthKey (num n) (.object i) 4 (.normal b,m))
      (sloppy : FunctionSurface.putValue false (num n) b = .normal (num n))
      (refused : b = false → m = u.heap) :
      Step s (.write x n) {u with heap:=m}
  | define (receiver : Loaded s x i u) (effect : Defined u.heap i n cfg m) :
      Step s (.define x n cfg) {u with heap:=m}
  | test {e : Expected} (got : Examined s p v t) (same : v = e.val) :
      Step s (.test p e) t

end JsProof.Test262.FunctionScriptLength
