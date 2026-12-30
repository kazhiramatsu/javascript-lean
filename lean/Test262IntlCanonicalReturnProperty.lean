import Test262IntlCanonicalReturnResult
import ObjectDelete
import ObjectArrayDescriptor

/-!
verifyProperty with a numeric key reads the descriptor and value,
tries another string, restores the old value and then deletes that
index. The final hole is observable. All three transitions use the
same object id. Each subsequent canonicalization sees its own array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonicalReturn
open Values Objects


open Intl.Canonical (output)
open Intl.Locales (text)
open Assign (indexKey lengthKey)
open IntlConstruction.Read (ascii)

def probe (x : Text) : Objects.Value :=
  text (if x = ascii "unlikelyValue" then ascii "unlikelyValue2" else ascii "unlikelyValue")

def updated (o : Object) (k : Key) (x : Text) := o.put k (.fresh (probe x))

def retry (h : Memory) (i : ObjectId) (o : Object) (k : Key) (x : Text) :=
  (h.setNode i (updated o k x)).setNode i o

def discard (h : Memory) (i : ObjectId) (o : Object) (k : Key) (x : Text) :=
  (retry h i o k x).setNode i (o.erase k)

structure Numeric (h : Memory) (i : ObjectId) (o : Object) (k : Key) (x : Text) : Prop where
  own : o.own k = some (.data (text x) true true true)
  value : ∀ call, Get call h i k (.object i) 1 (.normal (text x),h)
  different : probe x ≠ text x
  write : Arrays.Element o 2 true k {value:=some (probe x)} (updated o k x)
  readBack : ∀ call, Get call (h.setNode i (updated o k x)) i k (.object i) 1
    (.normal (probe x),h.setNode i (updated o k x))
  restore : Arrays.Element (updated o k x) 2 true k {value:=some (text x)} o
  deleted : Deletion.Removed (retry h i o k x) i k (.normal true,discard h i o k x)
  hole : (discard h i o k x).node i = some (o.erase k) ∧ (o.erase k).own k = none ∧
    (o.erase k).own lengthKey = some (Arrays.lengthDesc 2 true)

theorem different (x : Text) : probe x ≠ text x := by
  unfold probe
  split
  · next same =>
    rw [same]
    exact fun bad => by cases bad
  · next ne =>
    intro bad
    cases bad
    exact ne rfl

theorem probeIndex {h : Memory} {i o k x} (node : h.node i = some o)
    (own : o.own k = some (.fresh (text x)))
    (write : Arrays.element o 2 true k {value:=some (probe x)} = some (updated o k x))
    (put : (updated o k x).own k = some (.fresh (probe x)))
    (restore : Arrays.element (updated o k x) 2 true k {value:=some (text x)} = some o)
    (hole : (o.erase k).own k = none)
    (same : (o.erase k).own lengthKey = some (Arrays.lengthDesc 2 true)) :
    Numeric h i o k x := by
  have assigned := Heap.node_setNode node (updated o k x)
  have back := Heap.node_setNode assigned o
  exact ⟨own,fun _ => ⟨_,.own node own,.data⟩,different x,Arrays.element_iff.mp write,
    fun _ => ⟨_,.own assigned put,.data⟩,Arrays.element_iff.mp restore,.erase back own rfl,
    Heap.node_setNode back _,hole,same⟩

theorem first {h : Memory} {i x y} (node : h.node i = some (output 1 [x,y])) :
    Numeric h i (output 1 [x,y]) (indexKey 0) x :=
  probeIndex node rfl rfl rfl rfl rfl rfl

theorem second {h : Memory} {i x y} (node : h.node i = some (output 1 [x,y])) :
    Numeric h i (output 1 [x,y]) (indexKey 1) y :=
  probeIndex node rfl rfl rfl rfl rfl rfl

theorem kept {h : Memory} {i j} (ne : j ≠ i) (o k x) :
    (discard h i o k x).node j = h.node j := by
  unfold discard retry
  rw [Heap.node_setNode_other _ ne,Heap.node_setNode_other _ ne,Heap.node_setNode_other _ ne]

end JsProof.Test262.IntlCanonicalReturn
