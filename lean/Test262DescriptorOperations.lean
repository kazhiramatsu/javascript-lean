import Test262DescriptorArray

/-! Ordinary object built-ins. A descriptor returned to the test is a
fresh ordinary snapshot, so subsequent redefinitions cannot change its
own fields. Accessor identities remain references to the original functions.
Boxed strings and primitives expose their own keys through ToObject. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.DescriptorScripts
open Objects Values

open Objects.Properties

def methodValue : Option ObjectId → V
  | none => .undef
  | some i => .object i

def attributes (d : Descriptor) : Object :=
  let core := match d with
    | .data x writable .. =>
      (normalObject.put Field.value.key (.fresh x)).put Field.writable.key (.fresh (boolean writable))
    | .accessor g s .. =>
      (normalObject.put Field.getter.key (.fresh (methodValue g))).put Field.setter.key
        (.fresh (methodValue s))
  (core.put Field.enumerable.key (.fresh (boolean d.enumerable))).put Field.configurable.key
    (.fresh (boolean d.configurable))

def snapshot (h : Store) (base key : V) : Option (Outcome State V) := do
  match base with
  | .primitive .undef | .primitive .null => return (.typeError,h)
  | _ =>
    let k ← propertyKey h key
    let o ← match base with
      | .object i => do
        guard (accessible h i k)
        h.node i
      | input => Assign.wrapper (fun _ => some root) input
    match o.own k with
    | some d => return allocate h (attributes d)
    | none => return (.normal .undef,h)

def defineSingle (h : Store) (reflect : Bool) (target key attrs : V) : Option (Outcome State V) := do
  match target with
  | .object i =>
    let m := if reflect then Method.reflect else Method.object
    let k ← propertyKey h key
    if ordinary h i then defineProperty m hooks h h.nodes.length target k attrs
    else
      let fields ← toDescriptor hooks h h.nodes.length attrs
      fields.bind fun d t => applyFields m t i k d
  | _ => return (.typeError,h)

def manyAt (h : Store) (i : ObjectId) (src : V) : Option (Outcome State V) := do
  match src with
  | .object j =>
    if ordinary h i then defineProperties hooks h h.nodes.length i j
    else
      let obj ← h.node j
      let entries ← collect hooks h.nodes.length h j obj.ownKeys
      entries.bind fun ds t => commitFields i t ds
  | .primitive .undef | .primitive .null => return (.typeError,h)
  -- The first enumerable key is "0". Its value is one UTF-16 unit
  -- as a primitive String, which fails ToPropertyDescriptor.
  | .primitive (.text (_ :: _)) => return (.typeError,h)
  | _ => return (.normal (.object i),h)

def defineSeveral (h : Store) (target src : V) : Option (Outcome State V) := do
  match target with
  | .object i => manyAt h i src
  | _ => return (.typeError,h)

def withPrototype (h : Store) (proto : Option ObjectId) (src : V) : Option (Outcome State V) :=
  let (i,u) := h.allocate { prototype := proto }
  let t := if proto.any h.extra.arrays.contains then
      { u with extra := { u.extra with inheritsArray := i :: u.extra.inheritsArray } }
    else u
  match src with
  | .primitive .undef => some (.normal (.object i),t)
  | _ => manyAt t i src

def create (h : Store) (proto src : V) : Option (Outcome State V) := do
  match proto with
  | .primitive .null => withPrototype h none src
  | .object i =>
    guard (ordinary h i || h.extra.arrays.contains i)
    withPrototype h (some i) src
  | _ => return (.typeError,h)

def inspect (h : Store) (enumerable : Bool) (obj key : V) : Option (Outcome State V) := do
  let i ← receiver h obj
  guard (extendsRoot h i h.nodes.length)
  let o ← h.node i
  let k ← propertyKey h key
  guard (accessible h i k)
  let desc := o.own k
  let flag := if enumerable then desc.any Descriptor.enumerable else desc.isSome
  return (.normal (boolean flag),h)

def change (h : Store) (prevent : Bool) (obj : V) : Option (Outcome State V) := do
  match obj with
  | .object i =>
    let o ← h.node i
    if prevent then return (.normal obj,h.setNode i { o with extensible := false })
    return (.normal (boolean o.extensible),h)
  | _ => return (.normal (if prevent then obj else boolean false),h)

def operation (h : Store) (base key attrs : V) : Op → Option (Outcome State V)
  | .define reflect => defineSingle h reflect base key attrs
  | .defineMany => defineSeveral h base key
  | .descriptor => snapshot h base key
  | .create => create h base key
  | .own => inspect h false base key
  | .enumerable => inspect h true base key
  | .extensible => change h false base
  | .prevent => change h true base

def readValue (h : Store) (obj key : V) : Option (Outcome State V) := do
  let i ← receiver h obj
  let k ← propertyKey h key
  guard (accessible h i k)
  get invoke h i k obj h.nodes.length

end JsProof.Test262.DescriptorScripts
