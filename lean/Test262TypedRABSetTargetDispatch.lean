import Test262TypedRABSetTargetIterate
import Test262TypedRABSetTargetProxy

/-!
An ordinary source reaches range checking only after the target
validation and length read. In the out-of-bounds branch, the proxy
is never observed by set. Iterating it before set has a distinct
observable TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Species (big)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot exactCell Filled region)
open TypedSetCopy (Contents)
open TypedCtorCopy (readAt)
open DataViews (Bytes zeros)
open ForOf.Resize (scalar conversion)
open ByteConversions (Column atIndex)
open IteratorResizeEdit (cell pack unpackCells)
open IteratorResize (Buffer Region Image Name owner extent)
open IteratorRegrow (Views)
open IteratorStable (Setup)
open Resizable (Block)
open TypedRABSetSource (entries entry replace replace_length toIndex offset numeric)

open TypedRABSetSource (width)
open TypedRABOrigin (Compared)
open TypedRABSetSource.Dense (context state ops shift size route target)
open TypedArrays.Transfer (Runs choose)

theorem separate : owner ≠ 0 := by decide

def TooLong (w : Witness) (le : Bool) (b : Block) (x : Option Nat) (ys : Column) :=
  Runs (context w x) (ops w le) (state ys b.data) .start
    ⟨.range,.rangeError,state ys b.data⟩

theorem excessive {w : Witness} {n : Nat} {ys : Column} {x : Option Nat}
    (le : Bool) (b : Block) (apart : w.id ≠ 0) (live : w.length = some n)
    (ok : toIndex x ≤ 10) (short : ys.length ≤ 10) (bad : n < toIndex x+ys.length) :
    TooLong w le b x ys := by
  apply route apart live ok short
  have gt : n < ys.length + toIndex x := by rw [Nat.add_comm];exact bad
  rw [choose,ite_eq_left gt]
  exact .stop

def Stops (w : Witness) (x : Option Nat) :=
  ∀ (S : Type) (actions : TypedArrays.Transfer.Ops S) (h : Heap S),
    TypedArrays.Transfer.typed actions.has (context w x).receiver = some w.id →
    actions.toNumber h (context w x).offset = some (.normal (numeric x),h) →
    actions.info h w.id = none →
    Runs (context w x) actions h .start ⟨.target,.typeError,h⟩

theorem stops (w : Witness) {x : Option Nat} (ok : toIndex x ≤ 10) : Stops w x := by
  intro S actions h brand offset invalid
  exact TypedArrays.Transfer.after_offset (start:=some (toIndex x))
    brand offset (by rw [TypedRABSetSource.index ok];rfl) invalid

def Unread (w : Witness) (le : Bool) (x : Option Nat) (b : Block) :=
  Runs (context w x) (ops w le) ⟨Trap.world.nodes,b.data⟩ .start
    ⟨.target,.typeError,⟨Trap.world.nodes,b.data⟩⟩

theorem unread {w : Witness} {x : Option Nat} (le : Bool) (b : Block)
    (invalid : w.length = none) (ok : toIndex x ≤ 10) : Unread w le x b := by
  apply stops w ok Bytes _ _ (target w le x)
  · change (TypedArrays.Transfer.scalarOffset (offset x)).map _ = _
    rw [TypedRABSetSource.argument];rfl
  change (if w.id = w.id then w.length.map _ else none) = _
  rw [ite_eq_left rfl,invalid];rfl

inductive Rejected (r : Region) (e : Element) (le : Bool) (b : Block) (x : Option Nat) : Prop where
  | beforeRead : big e = false → (r.record e b).length = none →
      Stops (r.record e b) x → Unread (r.record e b) le x b → Rejected r e le b x
  | beforeSet : big e = true → Trap.Interrupted → Rejected r e le b x

theorem rejected {e : Element} {le : Bool} {s : Buffer} {b : Block} {r : Region}
    {x : Option Nat} (image : Image e le s b)
    (invalid : r.length s.size = none) (ok : toIndex x ≤ 10) : Rejected r e le b x := by
  cases family : big e with
  | false =>
    have gone := (IteratorResize.measured image).trans invalid
    exact .beforeRead family gone (stops _ ok) (unread le b gone ok)
  | true => exact .beforeSet family Trap.interrupted

inductive Copied (r : Region) (e : Element) (le : Bool) (b : Block)
    (xs : Packet) (x : Option Nat) : Expected → Block → Prop where
  | placed : Prepared e xs →
      TypedRABSetSource.Dense.Done (r.record e b) le x (entries e xs) b.data t →
      Copied r e le b xs x .returns {b with data:=t}
  | excessive : Prepared e xs →
      Arrays.literal none (TypedRABSetSource.Dense.slots (entries e xs)) =
        some (TypedRABSetSource.Dense.object (entries e xs)) →
      TooLong (r.record e b) le b x (entries e xs) → Copied r e le b xs x .range b
end JsProof.Test262.TypedRABSetTarget
