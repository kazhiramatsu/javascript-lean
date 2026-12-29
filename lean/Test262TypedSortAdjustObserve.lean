import Test262TypedSortAdjustWrite
import ObjectArrayDenseIncludes
import Test262Reflexivity

/-!
Route membership through Array.prototype.includes with actual dense Get
and SameValueZero. newData.length and both numeric reads are on the
ordinary ToNumbers array. The read proof needs only its own properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortAdjust
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResize.Read (nat width)
open KeyedTable.Read (take Reader Atom)
open ByteConversions (Column)
open IteratorResizeEdit (pack unpackCells transfer Packet)
open TypedArrayResize (format)
open TypedSortResize (full writes numbers observes)
open IteratorResizeCallback (emitted cells)
open Resizable (Block)
open TypedArrays.NatSort (scalar datum sign)
open TypedArrays.Order (Allowed Query)
open ArrayCallback.Dense (base buffer)
open ArraySearch.Dense (includes request found)
open ArrayCallback (indexValue)
open Assign (indexKey lengthKey)
open IteratorResizeEdit (Equal)

def dense (xs : Column) := xs.map Objects.Value.primitive

def Contains (xs : Column) (v : V) :=
  ∀ (S : Type) (call : Calls S) (h : Heap S) (id : ObjectId) (proto : Option ObjectId),
    h.node id = some (buffer proto (dense xs)) →
      ArraySearch.invoke (base call) h (request id v) xs.length =
        some (.normal (.primitive (.flag true)),h)

theorem contains {x} (mem : x ∈ source) :
    Contains (data source) (indexValue x) := by
  have every : source.all (fun n => found (indexValue n) (dense (data source))) = true :=
    by kernel_rfl
  rw [Values.checked_all] at every
  intro S call h id proto node
  have run := includes call (indexValue x) node
    (show (dense (data source)).length ≤ Arrays.maxLength by decide)
  rw [every x mem] at run
  exact run

def Reads (xs : Column) (k : Key) (v : V) :=
  ∀ (S : Type) (call : Calls S) (h : Heap S) (id : ObjectId) (proto : Option ObjectId),
    h.node id = some (buffer proto (dense xs)) →
      (base call).get h id k = some (.normal v,h)

inductive Examined (e : Element) (le : Bool) (d : Block) : Check → Prop where
  | exactArray : Equal full e le d xs → Examined e le d (.exactArray xs)
  | members : Equal full e le d ns →
      Reads ns lengthKey (indexValue n) →
      Reads ns (indexKey i) a → Contains xs a →
      Reads ns (indexKey j) b → Contains ys b →
      Examined e le d (.members n xs i ys j)

theorem inspect {x y : Nat} {e : Element} {le : Bool} {d : Block}
    (before : x ∈ source) (after : y ∈ source)
    (observed : Equal full e le d (data [x,y])) :
    Examined e le d (.members 2 (data source) 0 (data source) 1) := by
  refine .members observed ?_ ?_ (contains before) ?_ (contains after)
  · intro S call h id proto node
    exact (ArrayCallback.Dense.data call node (w:=true) (e:=false) (c:=false) rfl).2
  · intro S call h id proto node
    exact (ArrayCallback.Dense.data call node (w:=true) (e:=true) (c:=true) rfl).2
  · intro S call h id proto node
    exact (ArrayCallback.Dense.data call node (w:=true) (e:=true) (c:=true) rfl).2

theorem shrink {e : Element} {le : Bool} {b : Block} {xs : Packet}
    (image : Image e le (initial.after 2) b) (perm : xs.Perm source) :
    ∃ t d, Returned full e le (initial.after 2) b xs t d ∧
      Examined e le d (.members 2 (data source) 0 (data source) 1) := by
  have len := perm.length_eq
  match xs with
  | [] | [_] => cases len
  | a::b::rest =>
    obtain ⟨t,d,ret,values⟩ := tracking image perm
    have read := observes ret.image
    rw [values] at read
    exact ⟨t,d,ret,inspect (perm.mem_iff.mp (.head _))
      (perm.mem_iff.mp (.tail _ (.head _))) read⟩
end JsProof.Test262.TypedSortAdjust
