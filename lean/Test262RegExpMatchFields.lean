import Test262RegExpMatchCustom

/-! Ordinary object literals and data descriptors used by @@matchAll
overrides. A plain borrowed receiver inherits Object.prototype.constructor.
It therefore reads @@species on the Object constructor before selecting
the default RegExp constructor. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatch
open Objects
open StringScripts (State World proto Member)
open SpeciesConstructor (ctorKey)
open RegExpIterator (functionPrototype)
open PrimitiveHome (key)

def borrowedBase : StringFlags.Realm :=
  let (ctor,t) := initial.heap.allocate (proto functionPrototype)
  let root : Object := {properties := [(Conversion.valueOfKey,BoxedBrand.link 2),
    (Conversion.toStringKey,BoxedBrand.link 3),(ctorKey,BoxedBrand.link ctor)]}
  {initial with heap := t.setNode 0 root}

theorem inherited :
    Get StringScripts.getter borrowedBase.heap 0 ctorKey (.object 0) 3
      (.normal (.object 46),borrowedBase.heap) ∧
    Get StringScripts.getter borrowedBase.heap 46 StringMatchIterator.species (.object 46) 3
      (.normal .undef,borrowedBase.heap) := ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩

abbrev Fields := List (Key × Member)

def fields (h : World) (xs : Fields) : Option (ObjectId × World) := do
  let (i,t) := h.allocate (proto 0)
  let (o,w) ← StringScripts.fields (proto 0) xs t
  return (i,w.setNode i o)

theorem object_created (ok : fields h xs = some (i,t)) :
    ∃ u o w, h.allocate (proto 0) = (i,u) ∧ h.node i = none ∧
      StringScripts.fields (proto 0) xs u = some (o,w) ∧ t = w.setNode i o := by
  unfold fields at ok
  split at ok
  next j u alloc =>
    obtain ⟨⟨o,w⟩,evaluated,rest⟩ := Assign.bind_some_iff.mp ok
    cases rest
    have fresh := h.allocate_fresh (proto 0)
    rw [alloc] at fresh
    exact ⟨u,o,w,alloc,fresh,evaluated,rfl⟩

def raising (r : StringFlags.Realm) (k : Key) : ObjectId × StringFlags.Realm :=
  let (i,t) := r.heap.allocate (proto 0)
  let (fn,h) := t.allocate (proto functionPrototype)
  let u := h.setNode i (proto 0 [(k,.accessor (some fn) none true true)])
  (i,⟨u,{r.scope with callbacks := (fn,.error) :: r.scope.callbacks}⟩)

def descriptor (h : World) (xs : Fields) : Option (ObjectId × World) := do
  let (i,t) := h.allocate (proto 0)
  let (v,u) ← fields t xs
  return (i,u.setNode i (proto 0 [(key "value",.fresh (.object v))]))

def defineFlags (r : StringFlags.Realm) (xs : Fields) : Option StringFlags.Realm := do
  let (i,t) ← descriptor r.heap xs
  let (.normal (.object j),u) ← Properties.defineProperty .object (StringFlags.hooks r.scope)
    t 3 (.object literalId) Strings.Protocol.flags (.object i) | none
  if j = literalId then return {r with heap := u}
  none

theorem defined_flags (ok : defineFlags r xs = some u) :
    ∃ i t, descriptor r.heap xs = some (i,t) ∧ u.scope = r.scope ∧
      Properties.defineProperty .object (StringFlags.hooks r.scope)
        t 3 (.object literalId) Strings.Protocol.flags (.object i) =
          some (.normal (.object literalId),u.heap) := by
  obtain ⟨⟨i,t⟩,desc,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,w⟩,applied,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next j _ eq =>
    cases eq
    split at rest
    next same => subst j;cases rest;exact ⟨i,t,desc,rfl,applied⟩
    next => cases rest
  next => cases rest

end JsProof.Test262.RegExpMatch
