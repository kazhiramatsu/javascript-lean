import Test262DateArgumentState
import ObjectDefineProperty
import ObjectCopyData

/-!
Evaluation of an attributes literal with one get property. A newly
allocated function throws a fresh Test262Error. The argument object
can be ordinary or a Date, and the conversion never runs at setup.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DateArgumentGetter
open Objects Objects.Dates DateJSONCall DateArgument
open GeneratorMeta (key)
open DateHintRealm (symbol fn)

def hooks : Properties.Hooks State :=
  ⟨getter,fun h i => callable h (.object i)⟩

def descriptor (w : Store) := w.push plain none
def nextFn (w : Store) := (descriptor w).heap.nodes.length

def closure (w : Store) : Store :=
  let u := (descriptor w).push fn none
  {u with heap := register u.heap (nextFn w) (.raise [])}

def attributes (w : Store) : Store :=
  let u := closure w
  let value := plain.put (key "get") (.fresh (.object (nextFn w)))
  {u with heap := u.heap.setNode w.heap.nodes.length value}

theorem descriptor_created (w : Store) :
    let i := w.heap.nodes.length
    let j := nextFn w
    w.heap.node i = none ∧ (descriptor w).heap.node i = some plain ∧
    (descriptor w).heap.node j = none ∧ (closure w).heap.node j = some fn ∧
    Copy.create (closure w).heap i (key "get") (.object j) =
      some (.normal true,(attributes w).heap) := by
  obtain ⟨absent,node,_,_⟩ := w.pushed plain none
  obtain ⟨missing,allocated,_,keep⟩ := (descriptor w).pushed fn none
  refine ⟨absent,node,missing,allocated,?_⟩
  have got : (closure w).heap.node w.heap.nodes.length = some plain := (keep.2 _ _ node).1
  rw [Copy.create,got];rfl

def install (w : Store) (i : ObjectId) : Option Store := do
  let u := attributes w
  let (.normal (.object x),h) ← Properties.defineProperty .object hooks u.heap 4
    (.object i) (.symbol symbol) (.object w.heap.nodes.length) | none
  guard (decide (x = i))
  return {u with heap := h}

def Installed (w : Store) (i : ObjectId) (t : Store) :=
  let source := attributes w
  ∃ d u before after,
    Properties.toDescriptor hooks source.heap 4 (.object w.heap.nodes.length) = some (.normal d,u) ∧
    d.valid = true ∧ u.node i = some before ∧ Properties.Applied before (.symbol symbol) d after ∧
    t.heap.node i = some after ∧ t.heap = u.setNode i after ∧ t.internal = source.internal

theorem installed {w i t} (ok : install w i = some t) : Installed w i t := by
  unfold install at ok
  obtain ⟨⟨answer,h⟩,got,ok⟩ := Assign.bind_some_iff.mp ok
  cases answer with
  | normal v =>
    cases v with
    | object x =>
      change (do guard (decide (x = i)); pure ({attributes w with heap := h} : Store)) = some t at ok
      obtain ⟨same,endState⟩ := DescriptorScripts.guard_then.mp ok
      have eq : x = i := of_decide_eq_true same
      have final : ({attributes w with heap := h} : Store) = t := Option.some.inj endState
      subst x
      subst t
      obtain ⟨d,u,b,a,read,valid,node,attr,put,change⟩ := Properties.successful_definition got
      exact ⟨d,u,b,a,read,valid,node,attr,put,change,rfl⟩
    | _ => cases ok
  | _ => cases ok

def prepared := DateArgument.base.push plain none
def accessor := plain.put (.symbol symbol) (.accessor (some 24) none false false)
def poisoned : Store :=
  let u := attributes prepared
  {u with heap := u.heap.setNode 22 accessor}

def Defined : Prop :=
    IntrinsicOwn.Reads prepared.heap 12 (key "defineProperty") (.object 13) ∧
    IntrinsicOwn.Reads prepared.heap 10 (key "toPrimitive") (.symbol symbol) ∧
    install prepared 22 = some poisoned ∧ Installed prepared 22 poisoned ∧
    poisoned.heap.extra.events = []

theorem defined : Defined :=
  ⟨IntrinsicOwn.HasSlot.read (show IntrinsicOwn.HasSlot prepared.heap 12 (key "defineProperty")
    (.data (.object 13) true false true) from ⟨DateJSONRealm.put fn "defineProperty" 13,rfl,rfl⟩),
    IntrinsicOwn.HasSlot.read (show IntrinsicOwn.HasSlot prepared.heap 10 (key "toPrimitive")
      (.data (.symbol symbol) false false false) from ⟨DateHintRealm.symbols,rfl,rfl⟩),
    rfl,installed rfl,rfl⟩

end JsProof.Test262.DateArgumentGetter
