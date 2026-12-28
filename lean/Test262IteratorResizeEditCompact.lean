import Test262IteratorResizeEditCompare

/-!
A short scalar packet between commands prevents replay from reducing
all previous method calls. It preserves the entire active byte image,
including the maximum capacity and every readable element.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (emitted cells concrete atIndex)
open IteratorStable (Rule Write Mutation Setup)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResize (span)
open IteratorStable (setCell)
open ForOf.Resize (scalar conversion load)
open TypedArrays (SetRead)


abbrev Packet := List Nat

def exportCells (s : Buffer) (i : Nat) : Nat → Packet
  | 0 => []
  | n+1 => s.cell i :: exportCells s (i+1) n

def cell : Packet → Nat → Nat
  | [],_ => 0
  | n::_,0 => n
  | _::xs,j+1 => cell xs j

def pack (s : Buffer) := exportCells s 0 s.size
def unpackCells (xs : Packet) : Buffer := ⟨xs.length,cell xs⟩

theorem width (s : Buffer) (i n : Nat) : (exportCells s i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [exportCells,List.length_cons,ih]

theorem shifted (s : Buffer) (i : Nat) {n k : Nat} (lt : k < n) :
    cell (exportCells s i n) k = s.cell (i+k) := by
  induction n generalizing i k with
  | zero => cases lt
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [exportCells,cell,ih _ (Nat.lt_of_succ_lt_succ lt)]
      rw [Nat.add_assoc,Nat.add_comm 1]

theorem transfer {e : Element} {le s b} (image : Image e le s b) :
    Image e le (unpackCells (pack s)) b := by
  have len : (unpackCells (pack s)).size = s.size := width ..
  refine ⟨len.symm ▸ image.bound,image.size.trans (congrArg (· * e.bytes) len.symm),
    image.max,?_⟩
  intro i live
  rw [len] at live
  change load _ _ _ _ = .primitive (scalar e (cell (exportCells s 0 s.size) i))
  rw [shifted _ _ live,Nat.zero_add]
  exact image.atIndex i live
end JsProof.Test262.IteratorResizeEdit
