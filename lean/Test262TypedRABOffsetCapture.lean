import Test262TypedRABOffsetRead
import Test262TypedRABSpanCoercion
import Test262TypedRABLengthGetter
import Test262TypedRABCallbackTarget

/-!
When an out-of-bounds view is passed to subarray, the source count is
zero, but the internal [[ByteOffset]] is retained. The observable
byteOffset getter instead returns zero. Both source shapes are captured
before the valueOf hook regrows the live buffer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Window (Prepared Span)
open TypedArrays.Species (Arguments Produced)
open TypedSpecies (resultId)
open TypedRABCallback (source home selected choose)
open TypedArrayStates (bufferId targetId)
open TypedRABLength (Shape Created created)
open TypedArrayBrands (number)
open TypedGetter (Returned)
open TypedRABSpan (request ops Converted)
open IteratorSearch (Edit start update)
open Resizable (Block Resize resized)

def Program.shape (p : Program) (c : Option Nat) : TypedRABLength.Shape := ⟨p.offset,c⟩
def Program.edit (p : Program) : Edit := ⟨p.capacity,.ofNat p.begin⟩
def Program.gone (p : Program) (c : Option Nat) : Witness :=
  ((p.shape c).layout .int8).record (.live 0)
def clipped (c : Option Nat) : Span := ⟨0,0,c.isNone⟩
def extent (c : Option Nat) : Option Nat := c.map (fun _ => 0)
def Program.args (p : Program) (c : Option Nat) : Arguments :=
  .region bufferId p.offset (extent c)

structure Captured (p : Program) (c : Option Nat) : Prop where
  visible : Returned ((p.shape c).layout .int8) (.live 0) .byteOffset (number 0)
  internal : (p.gone c).view.offset = p.offset
  empty : (p.gone c).length = none
  hook : Converted p.edit
  snapshot : Prepared (ops p.edit) (p.gone c)
    (request .subarray 0 (.first .omitted)) start (.normal (clipped c),update start)
  speciesArgs : (clipped c).arguments (p.gone c).view .subarray = p.args c

theorem captured {p : Program} (positive : 0 < p.offset) (c : Option Nat) : Captured p c := by
  have gone : (p.gone c).outOfBounds = true := by
    change decide (0 < (p.gone c).view.offset ∨ 0 < (p.gone c).view.endOffset 0) = true
    exact decide_eq_true (Or.inl positive)
  have empty := (TypedArrays.out_of_bounds gone).1
  have count : TypedArrays.Window.snapshot (p.gone c) .subarray = some 0 := by
    rw [TypedArrays.Window.snapshot,empty];rfl
  have cut : TypedRABSpan.cut .subarray (p.gone c).view.fixed 0 p.edit (.first .omitted) =
      clipped c := by
    have zero : TypedRABSpan.first 0 p.edit (.first .omitted) = 0 :=
      Nat.eq_zero_of_le_zero (ArrayEdit.relative_le ..)
    rw [TypedRABSpan.cut,zero]
    cases c <;> rfl
  refine ⟨TypedRABLength.read (TypedRABLength.below positive 1 c).2,rfl,empty,
    IteratorSearch.valueOf _,?_,?_⟩
  · exact cut ▸ TypedRABSpan.prepared count p.edit (.first .omitted)
  · cases c <;> rfl

end JsProof.Test262.TypedRABOffset
