import Test262ArraySortDeleteLoop

/-!
The pinned compareArray implementation reads a.length for the
precheck and again on every loop test, including the final false
condition. The own getter is pure and the expected array is dense.
Retain all six receiver reads and the four typed element reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortDelete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Fixed SetRead)
open TypedArrayResize (format)
open DataViews (Bytes zeros)
open Resizable (Block Resize resized)
open IteratorResize (Buffer Image owner extent span)
open IteratorResizeEdit (unpackCells memory)
open TypedSortResize (full writes Writes numbers)
open IteratorResizeCallback (cells)
open ForOf.Resize (scalar conversion load)
open Assign (indexKey lengthKey)
open ArraySortPair (data)
open TypedArrays.Order (Query)
namespace View
set_option exponentiation.threshold 4096
def Measured (s : Buffer) :=
  Get actor (realm s) owner lengthKey (.object owner) (realm s).nodes.length
    (.normal (data 4),realm s)

inductive Checked (e : Element) (le : Bool) (s : Buffer) (b : Block) :
    Nat → List Datum → Nat → Prop
  | done : Measured s → Checked e le s b 4 [] 1
  | more : i < 4 → Measured s → TypedRABBatch.ReadAt full s e le (active e b) i x →
      Checked e le s b (i+1) xs n → Checked e le s b i (scalar e x::xs) (n+1)

theorem loop {e le s b i xs} (ok : TypedSortResize.Reads full s e le (active e b) i xs)
    (size : i+xs.length = 4) :
    Checked e le s b i (xs.map (scalar e)) (xs.length+1) := by
  induction ok with
  | done =>
    rw [List.length_nil,Nat.add_zero] at size
    cases size
    exact .done (overridden _).read
  | @step i x xs got _ ih =>
    rw [List.length_cons] at size
    have next : i+1+xs.length = 4 := by rw [Nat.add_right_comm];exact size
    exact .more (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq next))
      (overridden _).read got (ih next)

def Observes (e : Element) (le up : Bool) (b : Block) (xs : List Datum) :=
  xs.length = 4 ∧ Measured (finished up) ∧
  Checked e le (finished up) b 0 xs 5

theorem compare {e le up b} (shown : Visible e le up b) :
    Observes e le up b (results up) := by
  have len : (output up).length = 4 := by cases up <;> rfl
  have ok := loop shown.elements (by rw [len])
  rw [shown.values,len] at ok
  exact ⟨by cases up <;> rfl,shown.own,ok⟩

def Verified (xs : List Datum) :=
  ∀ le qs rs, Schedule qs → Schedule rs →
    ∃ u v, Round .uint8 le qs true probed u ∧ Observes .uint8 le true u xs ∧
      Round .uint32 le rs true u v ∧ Observes .uint32 le true v xs

theorem observed : Verified (results true) := by
  intro le qs rs a b
  obtain ⟨u,v,x,y⟩ := both.2 le true true qs rs a b
  exact ⟨u,v,x,compare x.proof,y,compare y.proof⟩

theorem order_matters (up : Bool) : decide (results up = results true) = up := by
  cases up <;> kernel_rfl

end View
end JsProof.Test262.ArraySortDelete
