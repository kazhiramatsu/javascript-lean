import Test262ResourceInspectRead
import Test262IntrinsicTypeRules

/-! The proposal cannot choose a probe location. Resolve the symbol
and the getter through the original intrinsics. Value expressions
are evaluated before the helper compares attributes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.ResourceInspect
open Objects ResourceStack ResourceBuiltin
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

def Part.holder : Part → ObjectId
  | .parent => 3
  | .name | .length => 5
  | _ => 4

def Part.attr (k : Family) : Part → Key
  | .parent => key "prototype"
  | .ctor => key "constructor"
  | .tag => .symbol 2
  | .symbol => .symbol (marker k)
  | .getter => key "disposed"
  | .name => key "name"
  | .length => key "length"

def Part.proposed : Part → V
  | .length => num 1
  | _ => str "unlikelyValue"

def inspect (k : Family) (h : World) (p : Part) : Option World := do
  guard (root k h)
  match p with
  | .getter | .name | .length =>
    let h ← GlobalVar.introduce 2 h (key "descriptor")
    let (i,t) ← snapshot k h
    let u ← GlobalVar.place 2 t (key "descriptor") (.object i)
    guard (load k u 2 "descriptor" = some (.object i))
    guard (load k u i "get" = some (.object 5))
    if p = .getter then
      guard (IntrinsicType.typeOf (ResourceStack.callable u) (.object 5) = str "function")
      let setter ← load k u i "set"
      guard (IntrinsicType.typeOf (ResourceStack.callable u) setter = str "undefined")
    if p = .name then guard (load k u 5 "name" = some (str "get disposed"))
    return u
  | .symbol | .tag =>
    guard (load k h 2 "Symbol" = some (.object 19))
    let name := if p = .tag then "toStringTag" else disposeSymbol k
    let .symbol id ← load k h 19 name | none
    guard (p.attr k = Key.symbol id)
    return h
  | _ => return h

def resolve (k : Family) (h : World) : Expression → Option V
  | .literal v => some v
  | .constructor => load k h 2 k.name
  | .disposal => load k h 4 k.dispose

def Part.entry (k : Family) (p : Part) (h : World) : Option Descriptor := do
  let o ← h.node p.holder
  o.own (p.attr k)

def requireValue (p : Program) : Bool :=
  match p.part with
  | .ctor | .tag | .length => true
  | .symbol => !p.compareAlias
  | _ => false

def accepts (p : Program) (h : World) (d : Descriptor) : Bool :=
  let f := p.expected
  let common := f.enumerable = some false ∧ f.configurable = some d.configurable
  match d with
  | .data v w false c =>
    decide (common ∧ f.writable = some w ∧ (c = false → w = false) ∧
      v ≠ p.part.proposed ∧ f.value.isSome = requireValue p ∧
      (p.compareAlias = true → p.part = .symbol ∧ load p.k h 4 p.k.dispose = some v)) &&
    (match f.value with | none => true | some expr => decide (resolve p.k h expr = some v))
  | .accessor .. =>
    decide (d = accessor ∧ common ∧ p.part = .getter ∧ f.writable = none ∧
      f.value = none ∧ p.compareAlias = false)
  | _ => false

def check (p : Program) : Bool :=
  match inspect p.k (realm p.k) p.part with
  | none => false
  | some h => (p.part.entry p.k h).any (accepts p h)

end JsProof.Test262.ResourceInspect
