import Test262IteratorConcatMetaRealm

/-!
The comparison prototype is obtained by calling values on a fresh
array then preparing map with a real identity arrow. The helper
under inspection is obtained by ordinary concat acquisition, with
zero arguments or with the parsed iterable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatMeta
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)
open IteratorBox.Driver (core byRequest property)
open Iteration.Helper (phase)
open IteratorTrace (helperProto)
open IteratorPlan (Binding)
open IteratorFrom (ObjectResult)
open IteratorTrace (reserve)
open IteratorConcat (Session installed begin ask)
open IteratorInner.ValuesPath (atNat beginAt actions)
open IteratorTrace (arrayProto arrayObject valuesFn)
open GeneratorMeta (Probe ascii)
open IteratorConcat (concatId methodKey)
open IteratorShape (functionProto)

def mapHelper : Option (ObjectId × Memory) := do
  let (i,h) := initial.allocate IteratorStream.fresh
  guard (decide (staticRead h i (key "values") = some (.object valuesFn)))
  let (.normal (.object cursor),t) ← beginAt h i | none
  let (arrow,u) := t.allocate func
  let a := extend (mapActions arrow (fun h v _ => some (.normal v,h))) actions
  let (r,v) ← IteratorCounter.prepare a .map u cursor arrow
  let (.normal (.object j),w) := IteratorTrace.createHelper v r (.map arrow) | none
  return (j,w)

def mapPrototype : Option (ObjectId × Memory) := do
  let (i,h) ← mapHelper
  return (← IteratorProps.parentOf h i,h)

theorem mapped {p z} (ok : mapPrototype = some (p,z)) :
    ∃ i, mapHelper = some (i,z) ∧ Lineage.direct z i = some (.normal (.object p),z) := by
  obtain ⟨⟨i,h⟩,ran,rest⟩ := unpack ok
  obtain ⟨_,proto,eq⟩ := unpack rest
  cases eq
  exact ⟨_,ran,IteratorProps.parent_of proto⟩

def source (h : Memory) (r : ObjectResult) : Actions × V × Memory :=
  let (fn,t) := h.allocate func
  let (i,u) := t.allocate {prototype := some root,properties := [(iteratorKey,.fresh (.object fn))]}
  let code : Actions := ⟨fun _ id => id == fn,fun _ self args h => do
    guard (decide (self = .object i) && args.isEmpty)
    let (next,z) := IteratorTrace.insert h (.action ⟨none,.step r.done r.value⟩)
    return IteratorTrace.allocate z {prototype := some root,properties := [(nextKey,.fresh (.object next))]}⟩
  (extend code IteratorInner.methodEffects,.object i,u)

def helpers (first : Datum) (r : ObjectResult) (second : Datum) : Option Memory := do
  let (p,h) ← mapPrototype
  let (s,u) ← begin actions h []
  let t ← inspect u p s first
  let (a,i,v) := source t r
  let (q,w) ← begin a v [i]
  inspect w p q second

def Helpers (first : Datum) (r : ObjectResult) (second : Datum) (z : Memory) :=
  ∃ p h s u t a i v q w, mapPrototype = some (p,h) ∧ begin actions h [] = some (s,u) ∧
    inspect u p s first = some t ∧ source t r = (a,i,v) ∧ begin a v [i] = some (q,w) ∧
    inspect w p q second = some z

theorem helpers_iff {first r second z} :
    helpers first r second = some z ↔ Helpers first r second z := by
  constructor
  · intro ok
    obtain ⟨⟨p,h⟩,map,rest⟩ := unpack ok
    obtain ⟨⟨s,u⟩,one,rest⟩ := unpack rest
    obtain ⟨t,read,rest⟩ := unpack rest
    obtain ⟨⟨q,w⟩,two,rest⟩ := unpack rest
    exact ⟨_,_,_,_,_,_,_,_,_,_,map,one,read,rfl,two,rest⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,map,one,read,fromObject,two,rest⟩
    cases fromObject
    exact repack map (repack one (repack read (repack two rest)))

def instanceCheck (a : Actions) (h : Memory) (vs : List V) : Option Memory := do
  let (s,t) ← begin a h vs
  let yes ← IteratorShape.hasInstance t iterCtor s.id
  guard yes
  return t

theorem reaches {a h vs z} (ok : instanceCheck a h vs = some z) :
    ∃ s p, begin a h vs = some (s,z) ∧
      (∀ call, Get call z iterCtor (key "prototype") (.object iterCtor)
        z.nodes.length (.normal (.object p),z)) ∧ Reach z s.id p := by
  obtain ⟨⟨s,t⟩,made,rest⟩ := unpack ok
  obtain ⟨b,hit,rest⟩ := unpack rest
  obtain ⟨_,yes,eq⟩ := unpack rest
  cases eq
  obtain ⟨p,found,path⟩ := IteratorShape.instance_path hit
  exact ⟨_,_,made,found,path.mp (guarded yes)⟩

def instances (r : ObjectResult) : Option Memory := do
  let h ← instanceCheck actions initial []
  let spec : IteratorConcat.SourceObject :=
    ⟨⟨none,none,none,.result r.done (some r.value)⟩,.absent⟩
  let (target,t) := IteratorConcat.make {heap := h} spec
  let (i,u) := IteratorConcat.wrap t (.known target)
  instanceCheck (IteratorConcat.actions u) u.heap [.object i]
end JsProof.Test262.IteratorConcatMeta
