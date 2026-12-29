import Test262TypedSwapsStorage
import Test262TypedArrayWriteSet

/-! Link each abstract swap to actual [[Get]] and [[Set]]. The canonical trace
uses the ordinary codec, and reads additionally quantify over every admitted
choice of implementation-specific floating NaN payload. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSwaps
open Values Objects
open TypedArrays (Element Witness)
open TypedArrays.Mirror (window upper exchange)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized lane)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open TypedSearch (KeyProof)

def Gets (w : Witness) (le : Bool) (s : History) (i : Nat) (x : Datum) :=
  ∀ pick, Admits pick s → ∀ (S : Type) (call : Calls S) (h : Heap S) (fuel : Nat),
    TypedArrayIndex.fetch call ⟨w,le,replay pick s⟩ h (Assign.indexKey i) (.object w.id) fuel =
      some (.normal (.primitive x),h)

def Sets (w : Witness) (le : Bool) (s : History) (i : Nat) (x : Datum) (t : History) :=
  ∀ (S : Type) (hook : TypedArrayWrite.Primitive S) (call : Calls S) (h : Heap S),
    TypedArrayWrite.setIndexed hook call ⟨w.id,w.view,le⟩ ⟨w.capacity,replay Update.word s,h⟩
      (Assign.indexKey i) (.primitive x) (.object w.id) =
      some (.normal true,⟨w.capacity,replay Update.word t,h⟩)

structure Swap (w : Witness) (le : Bool) (i j : Nat) (s t : History) : Prop where
  left : KeyProof i
  right : KeyProof j
  effects : ∃ x y r, Gets w le s i x ∧ Gets w le s j y ∧
    Sets w le s i y r ∧ Writes w le i [y] [y] s r ∧
    Sets w le r j x t ∧ Writes w le j [x] [x] r t

variable {w : Witness} {le : Bool} {a : Row} {s t : History} {n limit i j : Nat}

theorem Cells.gets (source : Cells w le limit a s) (hi : n ≤ limit) (size : w.length = some n)
    (key : KeyProof i) (inside : i < n) : Gets w le s i (a i) := by
  intro pick ok S call h fuel
  have read := (TypedArrayIndex.present (a:=⟨w,le,replay pick s⟩)
    key.canonical (key.valid _ _ size inside) h fuel).2.2 call (.object w.id)
  rw [source.read pick ok i (Nat.lt_of_lt_of_le inside hi)] at read
  exact read

theorem reflects {x : Datum} (size : w.length = some n) (key : KeyProof i) (inside : i < n)
    (written : Writes w le i [x] [x] s t) : Sets w le s i x t := by
  cases written with
  | cons conv encode _ tail =>
    cases tail
    intro S hook call h
    exact TypedArrayWrite.indexed_iff.mpr ⟨_,key.canonical,.same rfl
      (.done (.scalar rfl conv) (.hit (key.valid w n size inside) encode))⟩

theorem step (source : Cells w le limit a s) (hi : n ≤ limit) (size : w.length = some n)
    (names : Named n) (running : i < n/2) :
    ∃ t, Swap w le i (upper n i) s t ∧ Cells w le limit (exchange a i (upper n i)) t := by
  have pair := TypedArrays.Mirror.advancing.mpr running
  have lo := TypedArrays.Mirror.lower_lt running
  have up := TypedArrays.Mirror.inside lo
  obtain ⟨r,t,left,right,ready⟩ := source.construct pair (Nat.lt_of_lt_of_le up hi)
  refine ⟨t,⟨names i lo,names _ up,a i,a (upper n i),r,?_,?_,?_,left,?_,right⟩,ready⟩
  · exact source.gets hi size (names _ lo) lo
  · exact source.gets hi size (names _ up) up
  · exact reflects size (names _ lo) lo left
  · exact reflects size (names _ up) up right

end JsProof.Test262.TypedSwaps
