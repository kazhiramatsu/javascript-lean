import Test262IteratorInnerThrow
import ObjectIteratorIndexedData

/-! The two classes are evaluated once. The array elements are created
before the loop. Each test body later allocates a fresh outer instance. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorInvalidInner
open Objects
open IteratorTrace (Memory Cell root)
open IteratorPlan (hidden staticRead static_get)
open GeneratorMeta (key V guarded)

inductive Element where
  | primitive (d : Values.Datum)
  | symbol (description : Option Values.Text)
  | ordinary
  | custom
  deriving Lean.ToExpr, Repr

structure Spec where
  initial : Nat
  field : IteratorClosure.Field
  before : Bool
  typeError : Bool
  after : Bool
  deriving Lean.ToExpr, Repr

structure Program where
  spec : Spec
  values : List Element
  deriving Lean.ToExpr, Repr

def symbolId := IteratorClosure.realm.nodes.length
def iteratorId := Symbols.Constant.iterator.id
def slot := Key.symbol iteratorId
def methodId := symbolId + 1
def symbolObject : Object := {properties := [(key "iterator",.data (.symbol iteratorId) false false false)]}

def initial : Memory :=
  let (_,h) := IteratorClosure.realm.allocate symbolObject
  (h.allocate IteratorShape.ordinaryFunction).2

def makeInvalid : ObjectId × Memory :=
  let (cls,h) := IteratorShape.makeClass initial ⟨IteratorShape.functionProto,some root⟩
  let p : Object := {prototype := some root,properties :=
    [(key "constructor",hidden cls),(slot,hidden methodId)]}
  (cls,h.setNode (cls+1) p)

theorem computed (call : Calls Cell) :
    Get call initial symbolId (key "iterator") (.object symbolId) initial.nodes.length
      (.normal (.symbol iteratorId),initial) ∧
    Get call makeInvalid.2 (makeInvalid.1+1) slot (.object (makeInvalid.1+1))
      makeInvalid.2.nodes.length (.normal (.object methodId),makeInvalid.2) :=
  ⟨static_get rfl call,static_get rfl call⟩

def item (h : Memory) (step : Nat) : Element → Option (V × Memory)
  | .primitive d => some (.primitive d,h)
  | .symbol _ => some (.symbol (Symbols.firstFree+step),h)
  | .ordinary =>
    let (i,t) := h.allocate {prototype := some root}
    some (.object i,t)
  | .custom => do
    let (i,t) ← IteratorTrace.instanceOf h makeInvalid.1
    return (.object i,t)

inductive Item (h : Memory) (step : Nat) : Element → V → Memory → Prop where
  | primitive : Item h step (.primitive d) (.primitive d) h
  | symbol : i = Symbols.firstFree+step → Item h step (.symbol s) (.symbol i) h
  | ordinary : h.allocate {prototype := some root} = (i,t) → Item h step .ordinary (.object i) t
  | custom : (∀ ops : Calls Cell, Get ops h makeInvalid.1 (key "prototype") (.object makeInvalid.1)
      h.nodes.length (.normal (.object p),h)) → h.node i = none →
      t.node i = some {prototype := some p} → Item h step .custom (.object i) t

theorem created {h step e v t} (ok : item h step e = some (v,t)) : Item h step e v t := by
  cases e with
  | primitive => cases ok;exact .primitive
  | symbol => cases ok;exact .symbol rfl
  | ordinary => cases ok;exact .ordinary rfl
  | custom =>
    rw [item] at ok
    obtain ⟨⟨i,u⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    cases rest
    obtain ⟨p,found,fresh,node⟩ := IteratorTrace.instanceOf_fresh made
    exact .custom (static_get found) fresh node

def items (h : Memory) (step : Nat) : List Element → Option (List V × Memory)
  | [] => some ([],h)
  | x::xs => do
    let (v,t) ← item h step x
    let (vs,u) ← items t (step+1) xs
    return (v::vs,u)

inductive Items : Memory → Nat → List Element → List V → Memory → Prop where
  | done : Items h step [] [] h
  | more : Item h step x v t → Items t (step+1) xs vs u → Items h step (x::xs) (v::vs) u

theorem made {h step xs vs u} (ok : items h step xs = some (vs,u)) :
    Items h step xs vs u := by
  induction xs generalizing h step vs with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    rw [items] at ok
    obtain ⟨⟨v,t⟩,one,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,others,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact .more (created one) (ih others)

end JsProof.Test262.IteratorInvalidInner
