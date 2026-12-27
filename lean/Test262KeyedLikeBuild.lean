import Test262KeyedLikeRead

/-!
Materialize the supplied object's properties. A class uses inherited
methods and a getter. An object literal installs fresh data properties.
An array uses ordinary assignment to three non-index property names.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedLike
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedTable (Binding)
open KeyedCombine (Call)

structure Instance where
  self : ObjectId
  shape : Shape
  getter : Option ObjectId
  hasFn : ObjectId
  keysFn : ObjectId

def put (h : World) (i : ObjectId) (k : Key) (v : V) : Option World := do
  let (.normal true,t) ← Objects.set plain.calls h i k v (.object i) h.nodes.length | none
  return t

def write (style : Style) (h : World) (i : ObjectId) (k : Key) (v : V) : Option World :=
  match style with
  | .object => ClassBuild.define h i k (.fresh v)
  | .array _ => put h i k v
  | .instanceOfClass => ClassBuild.define h i k (.data v true false true)

def size (shape : Shape) (h : World) (i : ObjectId) : Option (Option ObjectId × World) := do
  if let .instanceOfClass := shape.style then
    let (id,u) := h.allocate (ObjectBox.functionObject 0)
    let t ← ClassBuild.define u i Keyed.sizeKey (.accessor (some id) none false true)
    return (some id,t)
  let t ← write shape.style h i Keyed.sizeKey (.primitive (.number shape.count))
  return (none,t)

def method (style : Style) (h : World) (target : ObjectId) (k : Key) :
    Option (ObjectId × World) := do
  let (fn,t) := h.allocate (ObjectBox.functionObject 0)
  return (fn,← write style t target k (.object fn))

def shell (s : KeyedTable.State) : Style → Option (ObjectId × World)
  | .instanceOfClass => do
    let parent : ClassDefinition.Parent :=
      ⟨ObjectBox.Brand.function.prototype,some ObjectBox.Brand.ordinary.prototype⟩
    let (cls,t) ← ClassBuild.build s.heap "" parent
    return (cls.prototype,t)
  | .object => some (s.heap.allocate KeyedTable.object)
  | .array xs => do
    let (.object i,t) ← KeyedTable.dense s (xs.map Value.primitive) | none
    return (i,t.heap)

def receiver (h : World) (i : ObjectId) : Style → ObjectId × World
  | .instanceOfClass => h.allocate (Boxing.blank i)
  | _ => (i,h)

def build (s : KeyedTable.State) (shape : Shape) : Option (Instance × KeyedTable.State) := do
  let (i,h) ← shell s shape.style
  let (getter,t) ← size shape h i
  let (f,u) ← method shape.style t i Keyed.hasKey
  let (g,w) ← method shape.style u i Keyed.keysKey
  let (self,z) := receiver w i shape.style
  return (⟨self,shape,getter,f,g⟩,{s with heap := z})

def Built (s : KeyedTable.State) (shape : Shape) (arg : Instance) (z : KeyedTable.State) :=
  ∃ i h t u w final, shell s shape.style = some (i,h) ∧
    size shape h i = some (arg.getter,t) ∧
    method shape.style t i Keyed.hasKey = some (arg.hasFn,u) ∧
    method shape.style u i Keyed.keysKey = some (arg.keysFn,w) ∧
    receiver w i shape.style = (arg.self,final) ∧ arg.shape = shape ∧ z = {s with heap := final}

variable {s z : KeyedTable.State} {h t : World} {i : ObjectId}
  {k : Key} {v : V} {shape : Shape} {arg : Instance}

theorem put_iff : put h i k v = some t ↔
    Objects.Set plain.calls h i k v (.object i) h.nodes.length (.normal true,t) := by
  rw [set_iff]
  constructor
  · intro ok
    obtain ⟨⟨r,_⟩,set,done⟩ := unpack ok
    cases r with
    | normal b => cases b <;> cases done;exact set
    | _ => cases done
  · intro set;exact repack set rfl

theorem build_iff : build s shape = some (arg,z) ↔ Built s shape arg z := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,base,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,set,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,first,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,second,done⟩ := unpack ok
    cases done;exact ⟨_,_,_,_,_,_,base,set,first,second,rfl,rfl,rfl⟩
  · rintro ⟨_,_,_,_,_,_,base,set,first,second,recv,rfl,rfl⟩
    refine repack base (repack set (repack first (repack second ?_)))
    dsimp only
    rw [recv];rfl

theorem Built.no_slot (ok : Built s shape arg z) : z.tables = s.tables := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  rfl
end JsProof.Test262.KeyedLike
