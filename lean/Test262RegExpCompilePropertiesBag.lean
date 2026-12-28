import Test262RegExpCompilePropertiesInit

/-! Evaluate the nested object literal in order. The outer bag
gets own enumerable data properties, each referring to its own
descriptor object. Its get field refers to a new closure over the
named observer. Creating a descriptor never invokes that closure. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileProperties
open Objects
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpRecompile (Machine)
open RegExpFlagError (getterField)
open StringScripts (World proto getter)

abbrev Methods := List (ObjectId × String)

structure Builder where
  heap : World
  holder : Object
  methods : Methods

def append (b : Builder) (e : Entry) : Builder :=
  let (attr,fn,t) := getterField b.heap
  ⟨t,b.holder.put (key e.field) (.fresh (.object attr)),(fn,e.counter) :: b.methods⟩

def Added (b : Builder) (e : Entry) (t : Builder) :=
  ∃ a f, RegExpAccessor.Allocated b.heap a f t.heap ∧
    t.holder = b.holder.put (key e.field) (.fresh (.object a)) ∧
    t.methods = (f,e.counter) :: b.methods

theorem added (b : Builder) (e : Entry) : Added b e (append b e) :=
  ⟨_,_,RegExpAccessor.allocated _,rfl,rfl⟩

def build : Builder → List Entry → Builder
  | b,[] => b
  | b,e :: es => build (append b e) es

inductive Built : Builder → List Entry → Builder → Prop where
  | done : Built b [] b
  | next : Added b e t → Built t es u → Built b (e :: es) u

theorem built (b : Builder) (es : List Entry) : Built b es (build b es) := by
  induction es generalizing b with
  | nil => exact .done
  | cons e es ih => exact .next (added b e) (ih _)

structure Bag where
  id : ObjectId
  methods : Methods

def materialize (m : Machine) (es : List Entry) : Bag × Machine :=
  let (i,h) := m.heap.allocate (proto 0)
  let b := build ⟨h,proto 0,[]⟩ es
  (⟨i,b.methods⟩,{m with heap := b.heap.setNode i b.holder})

def Materialized (m : Machine) (es : List Entry) (bag : Bag) (t : Machine) :=
  ∃ h b, m.heap.allocate (proto 0) = (bag.id,h) ∧ m.heap.node bag.id = none ∧
    Built ⟨h,proto 0,[]⟩ es b ∧ bag.methods = b.methods ∧
    t.heap = b.heap.setNode bag.id b.holder ∧ t.slots = m.slots

theorem materialized (m : Machine) (es : List Entry) :
    Materialized m es (materialize m es).1 (materialize m es).2 :=
  ⟨_,_,rfl,m.heap.allocate_fresh (proto 0),built _ _,rfl,rfl,rfl⟩

def bind (m : Machine) (s : Setup) : Option (Bag × Machine) := do
  let (b,t) := materialize m s.entries
  let h ← GlobalVar.place globalId t.heap (key s.name) (.object b.id)
  return (b,{t with heap := h})

def Bound (m : Machine) (s : Setup) (b : Bag) (u : Machine) :=
  ∃ t, Materialized m s.entries b t ∧
    (∀ strict, GlobalVar.Placed globalId getter strict t.heap (key s.name) (.object b.id) u.heap) ∧
    u.slots = t.slots

theorem bound (ok : bind m s = some (b,u)) : Bound m s b u := by
  obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨_,materialized _ _,GlobalVar.placed getter hit,rfl⟩

end JsProof.Test262.RegExpCompileProperties
