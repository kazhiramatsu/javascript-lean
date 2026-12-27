import Test262LegacyAccessorsKey

/-!
Ordinary definitions and snapshots reuse the descriptor semantics. The
Object.create path accepts a proxy as the new prototype, with an ordinary
map of ordinary descriptors. A snapshot is freshly allocated and is not
an alias of the property later deleted by the harness.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.LegacyAccessors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Legacy (Method Side)
open ObjectLineage (globalId objectParent functionParent)
open ObjectBox (Brand)

def mapEntry (h : World) (entry : Key × Descriptor) :=
  match entry.2 with
  | .data (.object id) _ true _ => ordinaryPath h id h.nodes.length
  | _ => false

def create (h : World) (proto : V) (properties : V) : Option (V × World) := do
  let parent ← match proto with
    | .object i => some (some i)
    | .primitive .null => some none
    | _ => none
  let source ← match properties with
    | .primitive .undef => some none
    | .object id => do
      guard (ordinaryPath h id h.nodes.length)
      let o ← h.node id
      guard (o.properties.all (mapEntry h))
      pure (some id)
    | _ => none
  let (.normal v,t) ← Creation.run attrs h parent source | none
  return (v,t)

def evaluate (h : World) : Expr → Option (V × World)
  | .literal v => some (v,h)
  | .slot x => do return (← bindingValue h x,h)
  | .intrinsic m => do
    let o ← h.node Brand.ordinary.prototype
    let some (.data fn ..) := o.own (key m.name) | none
    return (fn,h)
  | .symbol _ =>
    some (.symbol h.extra.nextSymbol,{h with extra := {h.extra with nextSymbol := h.extra.nextSymbol+1}})
  | .function fn => some (closure h fn)
  | .empty => some (allocate h ordinary)
  | .put earlier k expr => do
    let (.object i,t) ← evaluate h earlier | none
    let (v,u) ← evaluate t expr
    let o ← u.node i
    return (.object i,u.setNode i (o.put k (.fresh v)))
  | .proxy target trap fn => do
    let (.object id,t) ← evaluate h target | none
    let (.object hook,u) ← evaluate t fn | none
    guard (ordinaryPath u id u.nodes.length && !callable u id)
    let some .thrower := body u hook | none
    let owner := ordinary.put (key trap.name) (.fresh (.object hook))
    return makeProxy (u.allocate owner).2 id u.nodes.length
  | .define base k desc => do
    let (.object i,t) ← evaluate h base | none
    let (.object j,u) ← evaluate t desc | none
    guard (ordinaryPath u i u.nodes.length && ordinaryPath u j u.nodes.length)
    let (.normal v,r) ← Objects.Properties.defineProperty .object attrs u u.nodes.length
      (.object i) k (.object j) | none
    return (v,r)
  | .prevent base => do
    let (.object i,t) ← evaluate h base | none
    guard (ordinaryPath t i t.nodes.length)
    let o ← t.node i
    return (.object i,t.setNode i {o with extensible := false})
  | .create proto none => do
    let (v,t) ← evaluate h proto
    create t v .undef
  | .create proto (some props) => do
    let (v,t) ← evaluate h proto
    let (w,u) ← evaluate t props
    create u v w
  | .snapshot base k => do
    let (.object i,t) ← evaluate h base | none
    guard (ordinaryPath t i t.nodes.length)
    let o ← t.node i
    match o.own k with
    | none => return (.undef,t)
    | some d => return allocate t (DescriptorScripts.attributes d)
  | .lookup x k => do
    let .object i ← bindingValue h x | none
    guard (ordinaryPath h i h.nodes.length)
    let (.normal v,t) ← Objects.get call h i k (.object i) h.nodes.length | none
    return (v,t)
  | .typeof arg => do
    let (v,t) ← evaluate h arg
    return (typeof t v,t)
end JsProof.Test262.LegacyAccessors
