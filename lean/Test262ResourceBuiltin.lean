import ObjectResourceBrand
import Test262ResourceStack

/-! Extended fresh realm used by detached calls and descriptor
observations. The opposite family has its own constructor and prototype.
A copied descriptor keeps the original getter's identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.ResourceBuiltin
open Objects ResourceStack
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

def opposite : Family → Family
  | .async => .sync
  | .sync => .async

theorem distinct (k : Family) : opposite k ≠ k := by cases k <;> intro bad <;> cases bad

inductive Member where
  | field | dispose | adopt | defer | move | use
  deriving Repr, DecidableEq, Lean.ToExpr

def Member.info (k : Family) : Member → String × ObjectId
  | .field => ("disposed",5)
  | .dispose => (k.dispose,6)
  | .move => ("move",7)
  | .use => ("use",8)
  | .defer => ("defer",9)
  | .adopt => ("adopt",10)

def Member.name (k : Family) (m : Member) := (m.info k).1
def Member.id (k : Family) (m : Member) := (m.info k).2

def getterObject :=
  (fn.put (key "length") (.data (num 0) false false true)).put (key "name")
    (.data (str "get disposed") false false true)

def prototype (k : Family) :=
  (holder k).put (.symbol 2) (.data (str k.name) false false true)

def extraGlobal (k : Family) :=
  ((global k).put (key (opposite k).name) (native 24)).put (key "Function") (native 26)

def realm (k : Family) : World :=
  let h := initial k
  let t := h.setNode 1 (plain.put (key "call") (native 23))
  let t := t.setNode 2 (extraGlobal k)
  let t := t.setNode 4 (prototype k)
  let t := t.setNode 5 getterObject
  let t := t.setNode 15 (objectCtor.put (key "getOwnPropertyDescriptor") (native 27))
  let t := t.setNode 19 (symbols.put (key "toStringTag") (fixed (.symbol 2)))
  let s := {t.extra.store with functions := [23,24,26,27] ++ t.extra.store.functions}
  { nodes := t.nodes ++ [fn,ctor 25,prototypeOf 24,ctor 1,fn]
    extra := {t.extra with store := s} }

def root (k : Family) (h : World) : Bool :=
  decide (load k h 2 k.name = some (.object 3)) &&
    decide (load k h 3 "prototype" = some (.object 4))

def snapshot (k : Family) (h : World) : Option (ObjectId × World) := do
  guard (load k h 2 "Object" = some (.object 15))
  guard (load k h 15 "getOwnPropertyDescriptor" = some (.object 27))
  guard (root k h)
  let (.normal (.object i),t) ← IntrinsicOwn.getOwnDescriptor h 4 0 (key "disposed") | none
  return (i,t)

theorem snapshot_fresh (k : Family) :
    let h := realm k
    let t := (h.allocate (IntrinsicOwn.materialize 0 accessor)).2
    snapshot k h = some (28,t) ∧ h.node 28 = none ∧
    IntrinsicOwn.Fresh h t 0 28 accessor ∧ load k t 28 "get" = some (.object 5) ∧
    load k t 28 "set" = some .undef := by
  have made := IntrinsicOwn.created (realm k) 0 accessor
  refine ⟨?_,?_,made,?_,?_⟩ <;> cases k <;> rfl

def fetch (k : Family) (m : Member) (h : World) : Option (V × World) := do
  guard (root k h)
  if m = .field then
    let (i,t) ← snapshot k h
    guard (load k t i "get" = some (.object 5))
    return (.object i,t)
  let f ← load k h 4 (m.name k)
  guard (f = .object (m.id k) ∧ callable h (m.id k) = true)
  return (f,h)

theorem lookup (k : Family) (m : Member) (notField : m ≠ .field) :
    (prototype k).own (key (m.name k)) = some (native (m.id k)) ∧
      callable (realm k) (m.id k) = true ∧
      load k (realm k) (m.id k) "call" = some (.object 23) := by
  cases m <;> first | exact False.elim (notField rfl) | cases k <;> exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.ResourceBuiltin
