import ObjectIntlResolvedArray
import ObjectReflectOrdinary

/-!
Inspect Object.getOwnPropertyDescriptor through the ordinary own
property operation and the shared FromPropertyDescriptor allocation.
The second lookup reads the fresh descriptor object's own booleans.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ResolvedRequest
open Values (Text)
open Filter (Memory)
open Reflection.Trap (flag)
open Canonical (output normal)
open ArrayCallback (indexValue)
open Assign (lengthKey indexKey)
open Options (field)
open Locales (text)

def describe (d : Descriptor) := Reflection.Trap.descriptor 0 (.full d)
def post (h : Memory) (d : Descriptor) := (h.allocate (describe d)).2

structure Data (h : Memory) (i : ObjectId) (k : Key) (v : Value) (e c : Bool) : Prop where
  own : ∀ call, Reflection.Performed 0 call h i (.own k)
    (.normal (.object h.nodes.length),post h (.data v true e c))
  writable : ∀ call, Get call (post h (.data v true e c)) h.nodes.length (field "writable")
    (.object h.nodes.length) 1 (.normal (flag true),post h (.data v true e c))
  configurable : ∀ call, Get call (post h (.data v true e c)) h.nodes.length (field "configurable")
    (.object h.nodes.length) 1 (.normal (flag c),post h (.data v true e c))

theorem data {h : Memory} {i o k v e c} (node : h.node i = some o)
    (slot : o.own k = some (.data v true e c)) : Data h i k v e c := by
  have allocation := Heap.node_allocate h (describe (.data v true e c))
  refine ⟨?_,?_,?_⟩
  · intro call
    refine ⟨o,node,?_⟩
    rw [slot]; rfl
  · intro call
    exact ⟨_,.own allocation (show (describe (.data v true e c)).own (field "writable") =
      some (.fresh (flag true)) from rfl),.data⟩
  · intro call
    exact ⟨_,.own allocation (show (describe (.data v true e c)).own (field "configurable") =
      some (.fresh (flag c)) from rfl),.data⟩

def result (h : Memory) (xs : List Text) := (normal 5 h xs).2

structure Shape (h : Memory) (xs : List Text) : Prop where
  extensible : ∀ call, Reflection.Performed 0 call (result h xs) h.nodes.length .extensible
    (.normal (flag true),result h xs)
  length : Data (result h xs) h.nodes.length lengthKey (indexValue xs.length) false false
  indices : ∀ k v, k < xs.length → Arrays.slot ((xs.map text).map some) k = some v →
    Data (result h xs) h.nodes.length (indexKey k) v true true

theorem shape {h : Memory} {xs} (created : Canonical.Created 5 h xs) : Shape h xs := by
  have node := created.node
  refine ⟨fun _ => ⟨_,node,rfl⟩,data node ?_,?_⟩
  · unfold output ArrayCallback.Dense.buffer
    rw [List.length_map]
    rfl
  · exact fun k v below slot => data node (created.indexed k v below slot).1

end JsProof.Objects.Intl.ResolvedRequest
