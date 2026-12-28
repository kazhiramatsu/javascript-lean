import Test262TemporalIncrementCheck
import ObjectCopyOrder

/-!
Ordinary CreateDataProperty and Get for fresh option literals. A later definition may change only the freshly allocated object. A spread copies the two enumerable own keys in creation order.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrement
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)

variable {S : Type} {r : Realm} {w t : World S}
  {i j d : ObjectId} {p : Program} {l : Layout} {f : Options.Field} {o : Object}
  {v : Objects.Value} {x : Number} {s : Text}

def plain (r : Realm) : Object := {prototype := some r.objectProto}
def put (o : Object) (k : Options.Field) (v : Objects.Value) : Object :=
  o.put (fieldKey k) (.fresh v)
def small (r : Realm) (s : Text) := put (plain r) .smallestUnit (.primitive (.text s))
def shared (r : Realm) (s : Text) (d : ObjectId) := put (small r s) .relativeTo (.object d)

/-- Only a newly allocated literal changes during property definition. -/
def replace (w : World S) (i : ObjectId) (o : Object) : World S :=
  {w with heap := w.heap.setNode i o}

def Defines (w : World S) (i : ObjectId) (k : Options.Field)
    (v : Objects.Value) (t : World S) : Prop :=
  Copy.create w.heap i (fieldKey k) v = some (.normal true,t.heap) ∧
  t.symbol = w.symbol ∧ t.internal = w.internal

def Fetch (w : World S) (i : ObjectId) (k : Options.Field) (v : Objects.Value) : Prop :=
  ∀ calls, Get calls w.heap i (fieldKey k) (.object i) 2 (.normal v,w.heap)

theorem define (node : w.heap.node i = some o) (ext : o.extensible = true)
    (absent : o.own (fieldKey f) = none) (v : Objects.Value) :
    Defines w i f v (replace w i (put o f v)) := by
  refine ⟨?_,rfl,rfl⟩
  rw [Copy.create,node,Option.map_some,Copy.canCreate,absent,ext]
  rfl

theorem define_at (node : w.heap.node i = some o) (next : Object) :
    (replace w i next).heap.node i = some next := Heap.node_setNode node _

theorem define_other (node : w.heap.node j = some o) (ne : j ≠ i) (next : Object) :
    (replace w i next).heap.node j = some o := (Heap.node_setNode_other _ ne _).trans node

theorem frame (fresh : w.heap.node i = none) (pres : w.extendsHeap t) (next : Object) :
    w.extendsHeap (replace t i next) := by
  refine ⟨pres.1,?_⟩
  intro j old node
  have diff : j ≠ i := fun eq => by rw [eq,fresh] at node; cases node
  obtain ⟨n,b⟩ := pres.2 j old node
  exact ⟨define_other n diff next,b⟩

theorem fetch (node : w.heap.node i = some o) (own : o.own (fieldKey f) = some (.fresh v)) :
    Fetch w i f v := fun _ => ⟨_,Search.own node own,Objects.Read.data⟩

theorem absent (h : Clean r w) (node : w.heap.node i = some o)
    (proto : o.prototype = some r.objectProto) (miss : o.own (fieldKey f) = none) :
    Fetch w i f .undef := by
  obtain ⟨_,base,root,no⟩ := h
  exact fun _ => ⟨_,Search.parent node miss proto (Search.missing base (no f) root),Objects.Read.absent⟩

theorem shared_order (r : Realm) (s : Text) (d : ObjectId) :
    (shared r s d).ownKeys = [fieldKey .smallestUnit, fieldKey .relativeTo] := by rfl

theorem shared_get (node : w.heap.node i = some (shared r s d)) :
    Fetch w i .smallestUnit (.primitive (.text s)) ∧ Fetch w i .relativeTo (.object d) := by
  exact ⟨fetch node rfl,fetch node rfl⟩

end JsProof.Test262.TemporalIncrement
