import Test262IteratorShapeSyntax
import ObjectLineage
import Test262ConstructorCalls

/-!
The prototype method table, static Iterator.from and their own
function prototype occupy separate nodes. The observable generator
chain uses the common generator prototype. This projection elides
a per-function prototype carrying no overrides of these names.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Cell Memory Response data root)
open IteratorStream (Env)

def ordinary : Env := {strict := true}

def functionProto := IteratorStream.initial.nodes.length
def fromId := functionProto + 1

def ordinaryFunction : Object := {prototype := some functionProto}

def prototypeObject : Object :=
  {(IteratorPlan.builtin.put IteratorStream.iteratorKey (hidden IteratorStream.identityFn))
    with prototype := some root}

def constructorObject :=
  (IteratorPlan.ctorObject iterProto (some functionProto)).put (key "from") (hidden fromId)

def initial : Memory :=
  {IteratorStream.initial with nodes :=
    prototypeObject :: List.replicate 11 ordinaryFunction ++
    constructorObject :: IteratorStream.initial.nodes.drop 13 ++
    [{prototype := some root},ordinaryFunction]}

def Entry.id : Entry → ObjectId
  | .prototype m => m.id
  | .fromFn => fromId

def Entry.name : Entry → String
  | .prototype m => m.label
  | .fromFn => "from"

def Entry.path : Entry → ObjectId
  | .prototype _ => iterProto
  | .fromFn => iterCtor

def Entry.description : Entry → JsProof.Test262.Properties.Method
  | .prototype m => ⟨["Iterator","prototype"],m.label,m.label,if m = .toArray then 0 else 1⟩
  | .fromFn => ⟨["Iterator"],"from","from",1⟩

def readPrototype (h : Memory) (id : ObjectId) : Option ObjectId := do
  let .object p ← staticRead h id (key "prototype") | none
  return p

theorem readPrototype_ok {h id p} (ok : readPrototype h id = some p) (ops : Calls Cell) :
    Get ops h id (key "prototype") (.object id) h.nodes.length (.normal (.object p),h) := by
  obtain ⟨v,read,rest⟩ := unpack ok
  cases v with
  | object i =>
    cases rest
    exact IteratorPlan.static_get read ops
  | _ => cases rest

def hasInstance (h : Memory) (ctor i : ObjectId) : Option Bool := do
  let p ← readPrototype h ctor
  Lineage.contains h i p

theorem instance_path {h ctor i b} (ok : hasInstance h ctor i = some b) :
    ∃ p, (∀ ops, Get ops h ctor (key "prototype") (.object ctor)
       h.nodes.length (.normal (.object p),h)) ∧ (b = true ↔ Reach h i p) := by
  obtain ⟨p,read,walk⟩ := unpack ok
  exact ⟨p,readPrototype_ok read,Lineage.contains_iff walk⟩

def prototype (h : Memory) (e : Entry) : Option Unit := do
  guard (decide (staticRead h e.path (key e.name) = some (.object e.id)))
  let (.normal (.object i),_) ← Lineage.direct h e.id | none
  guard (decide (i = functionProto))

def Prototype (h : Memory) (e : Entry) :=
  staticRead h e.path (key e.name) = some (.object e.id) ∧
  Lineage.direct h e.id = some (.normal (.object functionProto),h)

theorem prototype_iff {h e} : prototype h e = some () ↔ Prototype h e := by
  constructor
  · intro ok
    obtain ⟨_,read,rest⟩ := unpack ok
    obtain ⟨⟨exit,z⟩,found,rest⟩ := unpack rest
    cases exit with
    | normal val =>
      cases val with
      | object i =>
        have eq : i = functionProto := of_decide_eq_true (guarded rest)
        obtain ⟨o,_,same⟩ := Lineage.direct_iff.mp found
        have unchanged : z = h := congrArg Prod.snd same
        cases unchanged
        cases eq
        exact ⟨of_decide_eq_true (guarded read),found⟩
      | _ => cases rest
    | _ => cases rest
  · rintro ⟨read,found⟩
    unfold prototype
    rw [decide_eq_true read,found]
    rfl

theorem all_methods (e : Entry) :
    Prototype initial e ∧ ¬ Constructors.Constructible (.method e.description) := by
  refine ⟨?_,Constructors.method_not_constructor _⟩
  cases e with
  | fromFn => exact ⟨rfl,rfl⟩
  | prototype m => cases m <;> exact ⟨rfl,rfl⟩
end JsProof.Test262.IteratorShape
