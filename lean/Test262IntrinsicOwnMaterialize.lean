import Test262IntrinsicOwnSyntax

/-!
ECMA-262 (2025) §6.2.6.4. FromPropertyDescriptor for a complete own descriptor.
The data and accessor alternatives each create four fresh, ordinary data slots.
The identity of the old value or getter is preserved. No getter is invoked.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicOwn
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def functionValue : Option ObjectId → V
  | some i => .object i
  | none => .undef

def contents (d : Descriptor) : Part → Option V
  | .value => match d with | .data v .. => some v | _ => none
  | .writable => match d with | .data _ w .. => some (flag w) | _ => none
  | .getter => match d with | .accessor g .. => some (functionValue g) | _ => none
  | .setter => match d with | .accessor _ s .. => some (functionValue s) | _ => none
  | .enumerable => some (flag d.enumerable)
  | .configurable => some (flag d.configurable)

def materialize (proto : ObjectId) (d : Descriptor) : Object :=
  let o : Object := { prototype := some proto }
  let start := match d with
    | .data v w .. =>
      (o.put Part.value.key (.fresh v)).put Part.writable.key (.fresh (flag w))
    | .accessor g s .. =>
      (o.put Part.getter.key (.fresh (functionValue g))).put Part.setter.key
        (.fresh (functionValue s))
  (start.put Part.enumerable.key (.fresh (flag d.enumerable))).put
    Part.configurable.key (.fresh (flag d.configurable))

theorem materialized (proto : ObjectId) (d : Descriptor) (k : Part) :
    (materialize proto d).own k.key = (contents d k).map Descriptor.fresh := by
  cases d <;> cases k <;> rfl

def order : Descriptor → List Part
  | .data .. => [.value,.writable,.enumerable,.configurable]
  | .accessor .. => [.getter,.setter,.enumerable,.configurable]

theorem ordered (proto : ObjectId) (d : Descriptor) :
    (materialize proto d).creationOrder = (order d).map Part.key := by
  cases d <;> rfl

variable {S : Type}

def fromDescriptor (h : Heap S) (proto : ObjectId) : Option Descriptor → Outcome S V
  | none => (.normal .undef,h)
  | some d =>
    let (i,t) := h.allocate (materialize proto d)
    (.normal (.object i),t)

def getOwnDescriptor (h : Heap S) (i proto : ObjectId) (k : Key) :
    Option (Outcome S V) := do
  let o ← h.node i
  return fromDescriptor h proto (o.own k)

variable {h t : Heap S} {i j proto : ObjectId} {k : Key} {o : Object} {d : Descriptor}

theorem missing (node : h.node i = some o) (absent : o.own k = none) :
    getOwnDescriptor h i proto k = some (.normal .undef,h) := by
  rw [getOwnDescriptor,node]
  change some (fromDescriptor h proto (o.own k)) = _
  rw [absent]; rfl

structure Fresh (h t : Heap S) (proto j : ObjectId) (d : Descriptor) : Prop where
  allocated : h.node j = none
  result : t.node j = some (materialize proto d)
  preserves : ∀ {i o}, h.node i = some o → t.node i = some o
  extra : t.extra = h.extra

theorem created (h : Heap S) (proto : ObjectId) (d : Descriptor) :
    Fresh h (h.allocate (materialize proto d)).2 proto (h.allocate (materialize proto d)).1 d :=
  ⟨h.allocate_fresh _,h.node_allocate _,fun hit => Heap.allocate_preserves hit _,rfl⟩

theorem returned (node : h.node i = some o) (own : o.own k = some d) (proto : ObjectId) :
    ∃ j t, getOwnDescriptor h i proto k = some (.normal (.object j),t) ∧ Fresh h t proto j d := by
  refine ⟨_,_,?_,created h proto d⟩
  rw [getOwnDescriptor,node]
  change some (fromDescriptor h proto (o.own k)) = _
  rw [own];rfl

theorem Fresh.distinct (fresh : Fresh h t proto j d) (node : h.node i = some o) : j ≠ i := by
  intro eq
  rw [← eq,fresh.allocated] at node
  cases node

def Reads (h : Heap S) (i : ObjectId) (k : Key) (v : V) : Prop :=
  ∀ call, Get call h i k (.object i) 1 (.normal v,h)

theorem reads {v w e c} (node : h.node i = some o) (own : o.own k = some (.data v w e c)) :
    Reads h i k v :=
  fun _ => ⟨_,Search.own node own,Objects.Read.data⟩

theorem Fresh.read {f v} (fresh : Fresh h t proto j d) (hit : contents d f = some v) :
    Reads t j f.key v := by
  refine reads (w := true) (e := true) (c := true) fresh.result ?_
  rw [materialized,hit];rfl

def Present (h : Heap S) (i : ObjectId) (k : Key) (b : Bool) : Prop :=
  ∃ obj, h.node i = some obj ∧ (obj.own k).isSome = b

theorem Fresh.present {f b} (fresh : Fresh h t proto j d) (hit : (contents d f).isSome = b) :
    Present t j f.key b := by
  refine ⟨_,fresh.result,?_⟩
  rw [materialized,← hit]
  cases contents d f <;> rfl
end JsProof.Test262.IntrinsicOwn
