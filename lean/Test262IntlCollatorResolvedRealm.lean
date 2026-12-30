import Test262IntlCollatorResolvedProbe
import ObjectIntlEmptyOptionsFresh
import Test262IntlConstructionFacts

/-!
Keep both constructed Collators, both empty option bags and the two
resolved records in one ordinary heap. Testing the first record cannot
change the second.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorResolved
open Values Objects


open Intl.CollatorResolved
open IntlConstruction (initial classPrototype proto calls Proper proper Selected selected)
open GeneratorMeta (key fn Store)
open Intl (register initialized_here Slots)

def holder := (classPrototype .collator).put (key "resolvedOptions")
  (.data (.object 11) true false true)

def start : Store :=
  (((initial .collator).setNode proto holder).allocate
    (fn IntlConstruction.functionProto "resolvedOptions" 0)).2

def create (h : Store) := (h.allocate (ConstructorRealm.instanceObject proto)).2
def ready (h : Store) := Intl.EmptyOptions.fresh (create h)
def result (h : Store) (s : Defaults) := ((ready h).allocate (record s)).2

def enter (h : Store) (i : ObjectId) (s : Defaults) (slots : Slots) :=
  Intl.enter (register slots i .collator) "Collator" (.object i) [] (ready h)
    fun _ _ t => some (.normal (t.allocate (record s)).1,(t.allocate (record s)).2)

structure Run (h : Store) (i j : ObjectId) (s : Defaults) : Prop where
  constructed : Proper .collator .omitted h i (create h)
  clean : Intl.EmptyOptions.Clean .collator (create h)
  get : Get calls (ready h) i (key "resolvedOptions") (.object i) 2
    (.normal (.object 11),ready h)
  resolved : ∀ old, enter h i s old = some (.normal j,result h s)
  unused : (ready h).node j = none
  record : (result h s).node j = some (Intl.CollatorResolved.record s)

theorem first (s : Defaults) : Run start 12 14 s := by
  refine ⟨proper (selected (by kernel_rfl)) rfl,Intl.EmptyOptions.clean (by decide) _,
    get_iff.mpr rfl,?_,Heap.allocate_fresh (ready start) (record s),
    Heap.node_allocate (ready start) _⟩
  intro old
  rw [enter,Intl.accepts (initialized_here old _ .collator)]
  rfl

theorem second (s b : Defaults) : Run (result start s) 15 17 b := by
  have h : Selected .collator (result start s) :=
    ⟨IntlConstruction.registered _,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩
  refine ⟨proper h rfl,Intl.EmptyOptions.clean (by decide) _,get_iff.mpr rfl,?_,
    Heap.allocate_fresh (ready (result start s)) (record b),
    Heap.node_allocate (ready (result start s)) _⟩
  intro old
  rw [enter,Intl.accepts (initialized_here old _ .collator)]
  rfl

def finalHeap (s b : Defaults) := result (result start s) b
def asTests (h : Store) : Classes.Store := ⟨h.nodes,{}⟩

structure Pair (s b : Defaults) : Prop where
  one : Run start 12 14 s
  two : Run (result start s) 15 17 b
  fresh : Objects.Value.object 14 ≠ .object 17
  alive : (finalHeap s b).node 14 = some (record s)
  active : ∀ r v, Row.read s r = some v →
    Get calls (finalHeap s b) 14 (key r.name) (.object 14) 1 (.normal v,finalHeap s b)
  absent : ∀ r, Row.read s r = none → (record s).own (key r.name) = none
  helpers : ∃ t, IntlPluralProperties.Checked 14 (asTests (finalHeap s b)) (requests s schedule) t ∧
    t.node 17 = some (record b)

theorem pair {s : Defaults} (ok : Intl.PrototypeTaint.Default s.locale) (b : Defaults) :
    Pair s b := by
  have alive : (finalHeap s b).node 14 = some (record s) :=
    Heap.allocate_preserves (Heap.allocate_preserves (Heap.allocate_preserves (first s).record _) _) _
  obtain ⟨t,checked⟩ := inspected (h:=asTests (finalHeap s b)) (i:=14) ok alive
  have saved : t.node 17 = some (record b) :=
    (checked.preserved (j:=17) (by decide)).trans (second s b).record
  refine ⟨first s,second s b,by decide,alive,?_,?_,t,checked,saved⟩
  · intro k v eq
    have entry := slot s k
    rw [eq] at entry
    exact ⟨_,.own alive entry,.data⟩
  · intro k eq
    have entry := slot s k
    rw [eq] at entry
    exact entry

end JsProof.Test262.IntlCollatorResolved
