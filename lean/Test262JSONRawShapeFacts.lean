import Test262JSONRaw
import ObjectEnumerateOrdinary
import ObjectLineage

/-! Object.getPrototypeOf, Object.hasOwn, GetOwnPropertyKeys for
strings and symbols, and the final Get. Keep both fresh result
arrays in the heap while proving the raw node remains unchanged. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONRawShape
open Objects
open Objects.JSONRaw (Registry State frozen key name value)
open Values (Text)

def factory : Arrays.Factory Registry := ⟨some 1,fun _ r => r⟩
def namesArray : Object := Arrays.build (some 1) 1 [some (value name)]
def symbolsArray : Object := Arrays.build (some 1) 0 []
def names (s : State) := (s.allocate namesArray).2
def symbols (s : State) := (s.allocate symbolsArray).2

structure Observed (s : State) (i : ObjectId) (xs : Text) : Prop where
  proto : ∀ r, Lineage.objectGet r s (.object i) = some (.normal (.primitive .null),s)
  own : ∀ call box, (Assign.ordinary call box).own s i key =
    some (.normal (some (.data (value xs) false true false)),s)
  strings : ∀ call box,
    Enumerate.run (Enumerate.ordinary factory call box) s .names (.object i) =
      some ⟨.normal s.nodes.length,names s,
        [.effect (.keys i (.normal [key])),.array [value name] s.nodes.length]⟩
  symbols : ∀ call box,
    Enumerate.run (Enumerate.ordinary factory call box) (names s) .symbols (.object i) =
      some ⟨.normal (names s).nodes.length,JSONRawShape.symbols (names s),
        [.effect (.keys i (.normal [key])),.array [] (names s).nodes.length]⟩
  get : ∀ call, Get call (JSONRawShape.symbols (names s)) i key (.object i) 1
    (.normal (value xs),JSONRawShape.symbols (names s))

theorem observed {s : State} {i xs} (node : s.node i = some (frozen xs)) :
    Observed s i xs := by
  have kept : (names s).node i = some (frozen xs) := Heap.allocate_preserves node _
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro realm
    rw [Lineage.object_agrees]
    exact Lineage.direct_iff.mpr ⟨_,node,rfl⟩
  · intro call box
    exact Assign.ordinary_own node call box _
  · intro call box
    rw [Enumerate.names node]
    rfl
  · intro call box
    rw [Enumerate.symbols kept]
    rfl
  · intro call
    exact Objects.JSONRaw.observed (Heap.allocate_preserves kept _) call _

theorem array_values (s : State) :
    (names s).node s.nodes.length = some namesArray ∧
    (symbols (names s)).node s.nodes.length = some namesArray ∧
    (symbols (names s)).node (names s).nodes.length = some symbolsArray ∧
    Arrays.literal (some 1) [some (value name)] = some namesArray ∧
    Arrays.literal (some 1) [] = some symbolsArray :=
  ⟨s.node_allocate _,Heap.allocate_preserves (s.node_allocate _) _,
    (names s).node_allocate _,rfl,rfl⟩

end JsProof.Test262.JSONRawShape
