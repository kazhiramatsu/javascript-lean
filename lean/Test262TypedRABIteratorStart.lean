import Test262TypedRABIteratorRead

/-!
ECMA-262 (2025) §§23.2.3, 23.1.5. The native constructor, or a
subclass with unmodified prototypes, resolves the direct typed methods.
Validate before allocating a fresh Array Iterator at index zero.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABIterator
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open KeyedTable.Read (take word Reader)
open IteratorResize (Case Trace Final Fill Image written extent iterator heap owner method run)

open StringScripts (World getter proto)
open BoxedBrand (link)
open IteratorIndexed (base install)
open IteratorResize (Region)

-- The ordinary property lookup projection numbers the receiver zero.
-- The indexed projection numbers it owner. Neither exposes user calls.
def table (derived : Bool) : World :=
  let shared := proto 7 [(key "entries",link 4),(key "keys",link 5),
    (key "values",link 6),(IteratorObjects.iteratorKey,link 6)]
  ⟨[proto (if derived then 1 else 2),proto 2,proto 3,shared,{},{},{},{}],heap.extra⟩

def functionId : Indexed.Kind → Nat
  | .entry => 4
  | .key => 5
  | .value => 6

theorem lookup (derived : Bool) (k : Indexed.Kind) :
    Get getter (table derived) 0 (method k).property (.object 0) 4
      (.normal (.object (functionId k)),table derived) := by
  cases derived <;> cases k <;> exact get_iff.mpr rfl

def slots (r : Region) (e : Element) : TypedArrays.Slots :=
  fun id => if id = owner then some (r.view e) else none

def create (r : Region) (e : Element) (b : Block) (k : Indexed.Kind) :
    Objects.Completion IteratorIndexed.State :=
  match TypedArrays.validate (slots r e) (fun _ => .live b.size) (.object owner) with
  | .normal _ => .normal (install heap owner k)
  | _ => .typeError

variable {r : Region} {e : Element} {b : Block} {le : Bool} {s : IteratorResize.Buffer}

theorem valid (image : Image e le s b) (inside : r.endPos ≤ s.size) :
    TypedArrays.validate (slots r e) (fun _ => .live b.size) (.object owner) =
      .normal (r.record e b) := by
  refine TypedArrays.accepted_iff.mpr ⟨owner,r.view e,b.size,rfl,?_,rfl,?_,rfl⟩
  · rw [slots,ite_eq_left rfl]
  · rw [image.size]
    exact (IteratorResize.fits r e _).mpr inside

theorem invalid (image : Image e le s b) (outside : ¬ r.endPos ≤ s.size)
    (k : Indexed.Kind) : create r e b k = .typeError := by
  have bad : (r.record e b).outOfBounds = true := by
    cases hit : (r.record e b).outOfBounds with
    | true => rfl
    | false => exact False.elim (outside ((IteratorResize.bounds image).mp hit))
  have seen : slots r e owner = some (r.view e) := by rw [slots,ite_eq_left rfl]
  rw [create,TypedArrays.read_present seen]
  have line : TypedArrays.witness (fun _ => .live b.size) owner (r.view e) = r.record e b := rfl
  rw [line,bad]
  rfl

structure Started (r : Region) (e : Element) (b : Block) (k : Indexed.Kind) : Prop where
  methodRead : ∀ derived, Get getter (table derived) 0 (method k).property (.object 0) 4
    (.normal (.object (functionId k)),table derived)
  validation : TypedArrays.validate (slots r e) (fun _ => .live b.size) (.object owner) =
    .normal (r.record e b)
  issued : create r e b k = .normal (iterator k)
  fresh : heap.node (iterator k).id = none
  prototype : (iterator k).active.heap.node (iterator k).id = some (proto base.owner)
  source : (iterator k).active.cursor.source = some owner
  index : (iterator k).active.cursor.index = 0
  nextMethod : IteratorIndexed.inherited (iterator k).active (iterator k).id = true

theorem started (image : Image e le s b) (inside : r.endPos ≤ s.size)
    (k : Indexed.Kind) : Started r e b k := by
  refine ⟨fun d => lookup d k,valid image inside,?_,heap.allocate_fresh (proto base.owner),
    heap.node_allocate _,rfl,rfl,?_⟩
  · rw [create,valid image inside]
    rfl
  · cases k <;> rfl
end JsProof.Test262.TypedRABIterator
