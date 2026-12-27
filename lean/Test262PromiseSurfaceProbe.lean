import Test262PromiseSurfaceAccess

/-!
The pinned helper always performs its write probe before deletion. A rejected assignment to the getter-only species is checked with a second receiver-sensitive read. A Local transition preserves all other slots, the prototype and extensibility.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSurface
open Objects (ObjectId Key Object Descriptor)
open GeneratorMeta (Store trialValue writeCheck deleteCheck)

def Spec.matches (x : Spec) (old : V) (w e : Bool) : Bool :=
  x.writable == w && x.enumerable == e && x.configurable &&
    match x.expected with
    | none => true
    | some value => Properties.same old (.primitive value)

def visible (k : Key) (e : Bool) : Bool :=
  match k with
  | .string _ => true
  | .symbol _ => !e

-- In this scope symbol probes are hidden. Enumerable data properties
-- belong to the three own string keys of the returned record.
def data (h : Store) (i : ObjectId) (k : Key) (spec : Spec) : Option Store := do
  let o ← h.node i
  let .data old w e true ← o.own k | none
  guard (visible k e && spec.matches old w e)
  let ready ← writeCheck h i k old w
  deleteCheck ready i k true

def forbidden (h : Store) : Option Store := do
  let (.normal old,h) ← Objects.get access h ctor speciesKey (.object ctor) 1 | none
  let value ← trialValue old
  let (.normal _,h) ← Objects.set access h ctor speciesKey value (.object ctor) 1 | none
  let (.normal observed,h) ← Objects.get access h ctor speciesKey (.object ctor) 1 | none
  guard (!Properties.same observed value)
  return h

def species (h : Store) (write : Bool) : Option Store := do
  let o ← h.node ctor
  let d ← o.own speciesKey
  guard (decide (d = speciesDescriptor))
  let ready ← if write then forbidden h else some h
  deleteCheck ready ctor speciesKey true

def Owner.id (s : Start) : Owner → Option ObjectId
  | .proto => some PromiseSurface.proto
  | .getter => some PromiseSurface.getter
  | .record => s.data

def Probe.run (s : Start) (h : Store) : Probe → Option Store
  | .data base name spec => do PromiseSurface.data h (← base.id s) name spec
  | .accessor write => species h write

structure Local (h t : Store) (i : ObjectId) (k : Key) : Prop where
  other : ∀ j, j ≠ i → t.node j = h.node j
  kept : ∀ o, h.node i = some o → ∃ b, t.node i = some b ∧
    (∀ q, q ≠ k → b.own q = o.own q) ∧
    b.prototype = o.prototype ∧ b.extensible = o.extensible

theorem Local.still (h : Store) (i : ObjectId) (k : Key) : Local h h i k :=
  ⟨fun _ _ => rfl,fun o node => ⟨o,node,fun _ _ => rfl,rfl,rfl⟩⟩

theorem Local.update {h : Store} {i : ObjectId} {o : Object} {k : Key} (d : Descriptor)
    (hit : h.node i = some o) : Local h (h.setNode i (o.put k d)) i k := by
  refine ⟨fun _ ne => Objects.Heap.node_setNode_other h ne _,?_⟩
  intro b node
  cases Option.some.inj (hit.symm.trans node)
  exact ⟨_,Objects.Heap.node_setNode hit _,fun _ ne => o.own_put_other ne _,rfl,rfl⟩

theorem Local.remove {h : Store} {i : ObjectId} {o : Object} {k : Key}
    (hit : h.node i = some o) : Local h (h.setNode i (o.erase k)) i k := by
  refine ⟨fun _ ne => Objects.Heap.node_setNode_other h ne _,?_⟩
  intro b node
  cases Option.some.inj (hit.symm.trans node)
  exact ⟨_,Objects.Heap.node_setNode hit _,fun _ ne => o.own_erase_other ne,rfl,rfl⟩

theorem Local.trans {h t u : Store} {i : ObjectId} {k : Key}
    (a : Local h t i k) (b : Local t u i k) : Local h u i k := by
  refine ⟨fun j ne => (b.other j ne).trans (a.other j ne),?_⟩
  intro o node
  obtain ⟨v,hit,kept,p,e⟩ := a.kept o node
  obtain ⟨w,last,kept',p',e'⟩ := b.kept v hit
  exact ⟨w,last,fun q ne => (kept' q ne).trans (kept q ne),p'.trans p,e'.trans e⟩

end JsProof.Test262.PromiseSurface
