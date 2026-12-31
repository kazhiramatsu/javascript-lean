import Test262TemporalInstantInputConvert

/-!
The three entrances resolve through the same namespace. Accessor projections share one prototype. An error creates an unbranded object and assert.throws looks up its inherited constructor. Distinct constructors exclude every other exception kind.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInstantInput
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)
open TemporalBuiltin (ValueSlot Resolved resolved)
open IntrinsicOwn (HasSlot Reads)
open TemporalAccessor (Obtained)

def nsField : TemporalAccessor.Site := ⟨.instant,"epochNanoseconds"⟩
def msField : TemporalAccessor.Site := ⟨.instant,"epochMilliseconds"⟩

structure Realm extends TemporalAccessor.Realm where
  getterMs : ObjectId
  fromMs : ObjectId
  fromNs : ObjectId
  err : Fault → ObjectId
  parent : Fault → ObjectId

def Realm.ms (r : Realm) : TemporalAccessor.Realm :=
  {r.toRealm with getter := r.getterMs}

structure Live {S : Type} (r : Realm) (w : World S) : Prop where
  ns : TemporalAccessor.Live r.toRealm nsField w
  ms : TemporalAccessor.Live r.ms msField w
  fromMs : ValueSlot w.heap r.ctor "fromEpochMilliseconds" r.fromMs
  fromNs : ValueSlot w.heap r.ctor "fromEpochNanoseconds" r.fromNs
  callable : r.calls r.fromNs = true ∧ r.calls r.fromMs = true
  error : ∀ k, ValueSlot w.heap (r.parent k) "constructor" (r.err k)
  distinct : ∀ a b, r.err a = r.err b → a = b
  getters : r.getter ≠ r.getterMs

variable {S : Type} {r : Realm} {w t : World S}

theorem Live.later (h : Live r w) (ext : w.extendsHeap t) : Live r t :=
  ⟨h.ns.later ext,h.ms.later ext,TemporalBrand.keeps ext h.fromMs,
    TemporalBrand.keeps ext h.fromNs,h.callable,fun k => TemporalBrand.keeps ext (h.error k),
    h.distinct,h.getters⟩

def Lookup (strict : Bool) (r : Realm) (w : World S) : Entry → Prop
  | .ctor => Resolved strict w.heap r.root r.ctor (.ctor "Instant") ∧
      Reads w.heap r.ctor (key "prototype") (.object (r.proto .instant))
  | .millis => Resolved strict w.heap r.root r.fromMs (.method "Instant" false "fromEpochMilliseconds")
  | .nanos => Resolved strict w.heap r.root r.fromNs (.method "Instant" false "fromEpochNanoseconds")

theorem lookup (strict : Bool) (h : Live r w) (e : Entry) : Lookup strict r w e := by
  cases e with
  | ctor => exact ⟨resolved _ (.ctor h.ns.owner),HasSlot.read h.ns.prototype⟩
  | nanos => exact resolved _ (.method h.ns.owner h.fromNs)
  | millis => exact resolved _ (.method h.ns.owner h.fromMs)

def errorObject (r : Realm) (k : Fault) : Object := {prototype := some (r.parent k)}

def raise (r : Realm) (k : Fault) (w : World S) : Objects.Completion V × World S :=
  (.throwValue (.object w.heap.nodes.length),w.push (errorObject r k) none)

def Caught (r : Realm) (w t : World S) (k : Fault) :=
  ∃ i, raise r k w = (.throwValue (.object i),t) ∧
    w.heap.node i = none ∧ t.heap.node i = some (errorObject r k) ∧ t.internal i = none ∧
    (∀ call, Get call t.heap i (key "constructor") (.object i) 2
      (.normal (.object (r.err k)),t.heap)) ∧
    (∀ other, r.err k = r.err other → k = other)

theorem caught (h : Live r w) (k : Fault) : ∃ t, Caught r w t k ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,slot,pres⟩ := World.push_state w (errorObject r k) none
  obtain ⟨o,base,own⟩ := (h.later pres).error k
  refine ⟨_,⟨_,rfl,fresh,node,slot,?_,h.distinct k⟩,pres⟩
  intro call
  exact ⟨_,Search.parent node rfl rfl (.own base own),Objects.Read.data⟩

theorem instanceOf (live : Live r t)
    (made : World.Created w r.proto (.instant n) i t) :
    Target.Instance t.heap r.ctor i := by
  exact Target.instance_of (HasSlot.read live.ns.prototype _)
    (.found (Target.parentOf made.2.2.1 rfl))

end JsProof.Test262.TemporalInstantInput
