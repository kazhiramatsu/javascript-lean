import ObjectIntlSubclassMarked
import ObjectArrayLiteralIterator
import ObjectArrayDenseTrace

/-!
Extend the projection by the user array or by the Segments prototype.
The dense source array is consumed by the shared array iterator machine.
Its visible indices and object identity remain the same across calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Subclass
open Options (field ascii)
open ConstructorRealm (instanceObject)

def text (s : String) := Value.primitive (.text (ascii s))
def words := [ascii "foo", ascii "bar"]
def items := words.map (fun x => Value.primitive (.text x))
def array := ArrayCallback.Dense.buffer (some 10) items
def arrayPrototype := ({prototype:=some 0} : Object).put (.symbol 0) (.data (.object 12) true false true)
def layout : Iteration.Indexed.Layout := ⟨0,10⟩

def state (k : Kind) (only : Bool) : Memory :=
  let h := finish only k.property
  match k with
  | .list => {h with nodes:=h.nodes ++ [arrayPrototype,array,method]}
  | .segmenter => (h.allocate {prototype:=some 0}).2
  | _ => h

def Kind.args : Kind → List Value
  | .list => [.object 11]
  | .relative => [.primitive (.number (.ofNat 7)),text "day"]
  | .locale => []
  | .segmenter => [text "Hello"]

def Input (h : Memory) := h.node 11 = some array ∧ h.node 10 = some arrayPrototype

structure Consumed (h : Memory) : Prop where
  literal : Arrays.literal (some 10) (items.map some) = some array
  method : ∀ call, Get call h 11 (.symbol 0) (.object 11) 2 (.normal (.object 12),h)
  steps : ∃ z, Iteration.Indexed.Collected (Iteration.Indexed.plain layout)
    (Iteration.Indexed.start h 11 .value) items z ∧ z.heap.node 11 = some array ∧ z.cursor.source = none

theorem on_heap : Input (state .list false) := ⟨rfl,rfl⟩

theorem consumed {h : Memory} (input : Input h) : Consumed h := by
  refine ⟨rfl,fun _ => ⟨_,.parent input.1 rfl rfl
    (.own input.2 (Object.own_put _ _ _)),.data⟩,?_⟩
  refine Iteration.Indexed.Literal.suffix layout input.1 (n:=items.length)
    rfl (by decide) (Nat.zero_add _).symm ?_
  intro i v hit
  rw [Nat.zero_add]
  obtain ⟨idx,slot⟩ := ArrayJoin.Dense.slot id hit
  have small : items.length ≤ Arrays.maxLength := by decide
  have size : (items.map some).length ≤ Arrays.maxLength := by rw [List.length_map]; exact small
  change (Arrays.build _ _ (items.map some)).own _ = _
  rw [Arrays.build_slot _ _ size (Nat.lt_of_lt_of_le idx small)]
  rw [show Arrays.slot (items.map some) i = some v from slot]
  rfl

end JsProof.Objects.Intl.Subclass
