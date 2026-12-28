import Test262TypedViewLengthRead

/-!
ECMA-262 (2025) §§23.2.3, 23.2.5.1.3 and 10.4.5. Resolve each getter
on the shared prototype with the actual receiver. Even on an invalidated
view these three accessors return numbers. They do not throw for bounds.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedViewLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayStates (Layout bufferId targetId target)
open TypedArrayResize (Size)
open TypedArrayFamily (Family Features)
open TypedArrayInstances (Getter)
open TypedArrayBrands (enter number)
open Resizable (Block)
open KeyedTable.Read (take text word Reader Atom)
open IteratorResize.Read (nat)
open Assignments (ascii)

def Program.layout (p : Program) (e : Element) : Layout := ⟨e,p.offset*e.bytes,p.count⟩
def Program.fresh (p : Program) (e : Element) : Block :=
  ⟨p.initial*e.bytes,p.limit*e.bytes,DataViews.zeros⟩

def Program.ready (p : Program) :=
  decide (p.offset + p.count.getD 0 ≤ p.initial ∧ p.initial ≤ p.limit ∧ p.limit ≤ 64)

def Field.read (l : Layout) (n : Nat) : Field → Nat
  | .offset => (l.record (.live n)).byteOffset
  | .bytes => (l.record (.live n)).byteLength
  | .cells => (l.record (.live n)).length.getD 0

def GetNumber (l : Layout) (n : Nat) (field : Field) (value : Nat) : Prop :=
  let h := TypedArrayFamily.projection l.kind .prototype field.getter.key
  let k := TypedArrayProperties.propertyKey field.getter.key
  ∀ fallback : Calls Unit, Get (TypedArrayInstances.dispatch (l.store (.live n)) fallback)
    h (TypedArrayFamily.address .prototype l.kind) k target 2
    (.normal (number value),h)

theorem getter (l : Layout) (n : Nat) (f : Field) :
    GetNumber l n f (f.read l n) := by
  have ok : enter (l.store (.live n)) target [] f.getter.entry.route =
      some (.returned (number (f.read l n))) := by cases f <;> rfl
  exact TypedArrayStates.inherited_getter (g:=f.getter) ok

theorem zero_at_bounds {l : Layout} {n : Nat}
    (bad : (l.record (.live n)).outOfBounds = true) (f : Field) :
    f.read l n = 0 ∧ GetNumber l n f 0 := by
  obtain ⟨empty,size,offset⟩ := TypedArrays.out_of_bounds bad
  have equal : f.read l n = 0 := by
    cases f with
    | offset => exact offset
    | bytes => exact size
    | cells => rw [Field.read,empty];rfl
  exact ⟨equal,equal ▸ getter l n f⟩

theorem at_offset (e : Element) (n : Nat) :
    let l := Layout.mk e n none
    Field.cells.read l n = 0 ∧ Field.bytes.read l n = 0 ∧ Field.offset.read l n = n := by
  let l := Layout.mk e n none
  have size : (l.record (.live n)).length = some ((n-n)/e.bytes) :=
    TypedArrays.tracking_length rfl (Nat.le_refl _)
  rw [Nat.sub_self,Nat.zero_div] at size
  have ok : (l.record (.live n)).outOfBounds = false :=
    TypedArrays.live_iff.mpr ((TypedArrays.tracking_iff rfl).mpr (Nat.le_refl _))
  refine ⟨?_,?_,?_⟩
  · change Field.cells.read l n = _
    rw [Field.read,size];rfl
  · change Field.bytes.read l n = _
    rw [Field.read,TypedArrays.Witness.byteLength,size]
    exact Nat.zero_mul _
  · change Field.offset.read l n = _
    rw [Field.read,TypedArrays.Witness.byteOffset,ok]
    rfl

structure Allocated (p : Program) (e : Element) : Prop where
  bpe : TypedArrayFamily.own e .constructor (.named "BYTES_PER_ELEMENT") =
    some (.data (number e.bytes) false false false)
  capacity : (p.fresh e).size ≤ (p.fresh e).maximum ∧ (p.fresh e).maximum ≤ 512
  constructed : Resizable.create targetId (p.layout e).view (p.fresh e) =
    some ((p.layout e).record (.live (p.fresh e).size))

theorem allocated {p : Program} (ok : p.ready = true) (e : Element) : Allocated p e := by
  obtain ⟨inside,room,limit⟩ := of_decide_eq_true ok
  obtain ⟨bpe,width⟩ := TypedArrayResize.widths e
  have fits : (p.layout e).view.Fits (p.fresh e).size :=
    (IteratorResize.fits ⟨p.offset,p.count⟩ e p.initial).mpr inside
  exact ⟨bpe,⟨Nat.mul_le_mul_right _ room,Nat.mul_le_mul limit width⟩,
    Resizable.create_iff.mpr ⟨Nat.mul_mod_left _ _,fits,rfl⟩⟩
end JsProof.Test262.TypedViewLength
