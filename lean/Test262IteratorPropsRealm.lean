import Test262IteratorPropsRead

/-!
The standard realm and the disposal draft have distinct observable
surfaces. The source discovers Iterator.prototype by following the
actual array iterator's prototype chain twice.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorProps
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (staticRead hidden iterProto iterCtor)
open IteratorTrace (Cell Memory Response data root)
open IteratorShape (ordinary fromId functionProto)
open GeneratorMeta (Probe ascii)
open IntrinsicOwn (Part)

def first := IteratorShape.initial.nodes.length
def valueOfFn := first+4
def toStringFn := first+5
def disposeFn := first+6
def disposeKey := Key.symbol 13

def Site.getter : Site → ObjectId
  | .constructor => first
  | .tag => first+2

def Site.setter (s : Site) := s.getter+1
def Site.slot (s : Site) := Descriptor.accessor (some s.getter) (some s.setter) false true

def Site.value : Site → V
  | .constructor => .object iterCtor
  | .tag => str "Iterator"

def method (draft : Bool) := if draft then disposeFn else IteratorStream.identityFn
def methodKey (draft : Bool) := if draft then disposeKey else IteratorStream.iteratorKey

def proto (draft : Bool) : Object :=
  let o := IteratorShape.prototypeObject.put Site.constructor.key Site.constructor.slot
  let o := o.put Site.tag.key Site.tag.slot
  if draft then o.put disposeKey (hidden disposeFn) else o

def rootObject : Object :=
  {properties := [(key "valueOf",hidden valueOfFn),(key "toString",hidden toStringFn)]}

def realm (draft : Bool) : Memory :=
  let h := IteratorShape.initial.setNode iterProto (proto draft)
  let h := h.setNode root rootObject
  let h := h.setNode IteratorStream.identityFn (GeneratorMeta.fn functionProto "[Symbol.iterator]" 0)
  {h with nodes := h.nodes ++ List.replicate 6 IteratorShape.ordinaryFunction ++
    if draft then [GeneratorMeta.fn functionProto "[Symbol.dispose]" 0] else []}

theorem separate :
    staticRead (realm true) iterProto disposeKey = some (.object disposeFn) ∧
    search (realm false) iterProto disposeKey (realm false).nodes.length = some none ∧
    disposeKey ≠ IteratorStream.iteratorKey := by
  exact ⟨rfl,rfl,fun bad => by cases bad⟩

def parentOf (h : Memory) (i : ObjectId) : Option ObjectId := do
  let (.normal (.object p),_) ← Lineage.direct h i | none
  return p

theorem parent_of {h i p} (ok : parentOf h i = some p) :
    Lineage.direct h i = some (.normal (.object p),h) := by
  obtain ⟨⟨exit,t⟩,hit,rest⟩ := unpack ok
  cases exit with
  | normal v =>
    cases v with
    | object j =>
      cases rest
      obtain ⟨o,_,eq⟩ := Lineage.direct_iff.mp hit
      have same : t = h := congrArg Prod.snd eq
      cases same
      exact hit
    | _ => cases rest
  | _ => cases rest

def discover (draft : Bool) : Option Memory := do
  let (.object i,h) ← IteratorStream.openArray ⟨ordinary,realm draft⟩ [] | none
  let p ← parentOf h i
  let j ← parentOf h p
  guard (decide (j = iterProto))
  return h

theorem discovered {draft h} (ok : discover draft = some h) :
    ∃ i p, IteratorStream.openArray ⟨ordinary,realm draft⟩ [] = some (.object i,h) ∧
      Lineage.direct h i = some (.normal (.object p),h) ∧
      Lineage.direct h p = some (.normal (.object iterProto),h) := by
  obtain ⟨⟨value,t⟩,opened,rest⟩ := unpack ok
  cases value with
  | object i =>
    obtain ⟨p,first,rest⟩ := unpack rest
    obtain ⟨j,second,rest⟩ := unpack rest
    obtain ⟨_,test,eq⟩ := unpack rest
    cases eq
    have same : j = iterProto := of_decide_eq_true (guarded test)
    cases same
    exact ⟨i,p,opened,parent_of first,parent_of second⟩
  | _ => cases rest

def findMethod (draft : Bool) (h : Memory) (i : ObjectId) : Option Unit :=
  guard (decide (staticRead h i (methodKey draft) = some (.object (method draft))))

theorem method_found {draft h i} (ok : findMethod draft h i = some ()) (ops : Calls Cell) :
    Get ops h i (methodKey draft) (.object i) h.nodes.length (.normal (.object (method draft)),h) :=
  IteratorPlan.static_get (of_decide_eq_true (guarded ok)) ops
end JsProof.Test262.IteratorProps
