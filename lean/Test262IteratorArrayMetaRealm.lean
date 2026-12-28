import Test262IteratorArrayMetaRead

/-!
ECMA-262 (2025) §§18, 23.1.3.38, 23.1.3.40 and 23.1.5.2.
Resolve the two method identities and the holder from the shared
array realm. Descriptor probes include restoration and deletion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorArrayMeta
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (Probe ascii)
open KeyedTable.Read (Reader take text datum)
open IteratorObjects (iteratorKey nextKey)
open IteratorIndexed (base arrayProto)
open IteratorPlan (staticRead)
open StringScripts (getter proto)
open BoxedBrand (link)


open StringScripts (World)
open GeneratorMeta (Probed)

def arrayId := base.world.nodes.length

def global : Object :=
  ((base.world.node base.kind.globalId).getD {}).put (key "Array") (link arrayId)

def arrayWorld : World :=
  let h := base.world.setNode base.kind.globalId global
  let ctor := proto base.kind.functionPrototype
    [(key "prototype",.data (.object arrayProto) false false false)]
  {h with nodes := h.nodes ++ [ctor]}

structure Resolved : Prop where
  array : Get getter arrayWorld base.kind.globalId (key "Array") (.object base.kind.globalId) 1
    (.normal (.object arrayId),arrayWorld)
  prototype : Get getter arrayWorld arrayId (key "prototype") (.object arrayId) 1
    (.normal (.object arrayProto),arrayWorld)
  symbol : Get getter arrayWorld base.kind.globalId (key "Symbol") (.object base.kind.globalId) 1
    (.normal (.object base.kind.symbolId),arrayWorld)
  iterator : Get getter arrayWorld base.kind.symbolId (key "iterator") (.object base.kind.symbolId) 1
    (.normal (.symbol Symbols.Constant.iterator.id),arrayWorld)
  bracket : Get getter arrayWorld arrayProto iteratorKey (.object arrayProto) 1
    (.normal (.object base.valuesId),arrayWorld)
  named : Get getter arrayWorld arrayProto (key "values") (.object arrayProto) 1
    (.normal (.object base.valuesId),arrayWorld)

theorem resolved : Resolved :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,
    get_iff.mpr rfl,get_iff.mpr rfl⟩

structure Located : Prop where
  newArray : ArrayIterator.Created base
  actualParent : Lineage.objectGet StringCreation.boxes base.heap (.object base.iterator.1) =
    some (.normal (.object base.owner),base.heap)
  next : Get getter base.heap base.owner nextKey (.object base.owner) 1
    (.normal (.object base.nextId),base.heap)
  function : base.heap.node base.nextId =
    some (IteratorObjects.method base.kind.functionPrototype)

theorem located : Located :=
  ⟨ArrayIterator.created base,(ArrayIterator.created base).parents.1,get_iff.mpr rfl,rfl⟩

def packed (h : World) (helper : GeneratorMeta.Helpers) : Memory :=
  {helpers := helper, heap := ⟨h.nodes,()⟩}

def Site.realm : Site → Memory
  | .symbol => packed arrayWorld .property
  | _ => packed base.heap .property

def Site.owner : Site → ObjectId
  | .symbol => arrayProto
  | .next => base.owner
  | .length | .name => base.nextId

def Site.field : Site → Key
  | .symbol => iteratorKey
  | .next => nextKey
  | .name => key "name"
  | .length => Assign.lengthKey

def Site.Found : Site → Prop
  | .symbol => Resolved
  | _ => Located

theorem Site.found (s : Site) : s.Found := by
  cases s with
  | symbol => exact resolved
  | _ => exact located

def inspect (s : Site) (q : Probe) : Option Memory := do
  let (_,t) ← q.run s.realm s.owner s.field
  return t

theorem inspected {s q z} (ok : inspect s q = some z) :
    s.Found ∧ ∃ d, Probed s.realm s.owner s.field q d z := by
  obtain ⟨⟨d,_⟩,probe,rest⟩ := unpack ok
  cases rest
  exact ⟨s.found,d,GeneratorMeta.probed probe⟩

def method : JsProof.Test262.Properties.Method := ⟨["Array","prototype"],"values","values",0⟩
def attempt : Constructors.Attempt :=
  ⟨none,.arrow,⟨"Array",["prototype","values"]⟩,[],none⟩

theorem rejects :
    Resolved ∧ Constructors.HelperReturns (.method method) false ∧
    (∀ now n, Constructors.EvaluateNew [method] now attempt n .typeError n) :=
  ⟨resolved,Constructors.helper_false _,
    fun now n => Constructors.Attempt.run (a := attempt) (table := [method]) rfl now n⟩
end JsProof.Test262.IteratorArrayMeta
