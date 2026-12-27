import Test262ObjectLineageValues

/-!
Ordinary Object.create with data-only descriptor literals and the empty
enumerable case of ObjectDefineProperties. A primitive properties
argument still undergoes ToObject. A nonempty enumerable wrapper does
not silently count as an empty map.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLineage
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive PropertiesArg where
  | raw (v : V)
  | data (descriptors : List (Key × Properties.Fields))
  deriving Repr, Lean.ToExpr

def propertiesArg (h : World) : Source → Option (PropertiesArg × World)
  | .absent => some (.raw .undef,h)
  | .empty x => do
    let (v,t) ← operand h x
    return (.raw v,t)
  | .data fields => some (.data fields,h)

def defineFields (table : List (Key × Properties.Fields)) (h : World) (i : ObjectId) :
    List Key → Option World
  | [] => some h
  | k::ks => do
    let (_,d) ← table.find? fun pair => decide (pair.1 = k)
    let old ← h.node i
    let next ← Properties.define old k d
    defineFields table (h.setNode i next) i ks

def install (h : World) (i : ObjectId) : PropertiesArg → ResultOf
  | .raw (.primitive .undef) => some (.normal (.object i),h)
  | .raw (.object _) => none
  | .raw v => do
    let converted ← Lineage.coerce realm h v
    converted.bind fun source t => do
      let o ← t.node source
      guard (!o.properties.any (fun pair => pair.2.enumerable))
      return (.normal (.object i),t)
  | .data table => do
    let base : Object := {}
    let source := table.foldl (fun o pair => o.put pair.1 (.fresh .undef)) base
    let t ← defineFields table h i source.ownKeys
    return (.normal (.object i),t)

def ordinaryCreate (h : World) (proto : V) (arg : PropertiesArg) : ResultOf := do
  let some p := Prototypes.decode proto | return (.typeError,h)
  guard (p != some globalId)
  let (i,t) := h.allocate {prototype := p}
  let start := {t with extra := {t.extra with created := i::t.extra.created}}
  install start i arg

def create (h : World) (proto : V) (arg : PropertiesArg) : ResultOf := do
  let (result,t) ← ordinaryCreate h proto arg
  return (result,record t (.created proto result))
end JsProof.Test262.ObjectLineage
