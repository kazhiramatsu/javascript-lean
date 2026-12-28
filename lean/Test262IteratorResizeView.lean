import Test262IteratorResizeMemory

/-!
A view stores an offset in elements in the executable program.
Its Witness uses the actual element width and byte offset. The
receiver remains an object when its current view is out of bounds,
so the borrowed method creates an iterator in all such states.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Fixed SetRead Witness View)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar conversion observed load)
open TypedArrayResize (format)


open IteratorIndexed (Method initial install invoke inherited)
abbrev Kind := Indexed.Kind

def method : Kind → Method
  | .key => .keys
  | .value => .values
  | .entry => .entries

-- ArrayBuffer bytes and the projected ordinary heap use separate
-- address spaces. The wrapper has a fresh ordinary receiver identity.
def owner := initial.nodes.length
def heap := (initial.allocate {}).2

def iterator (kind : Kind) := install heap owner kind

theorem borrowed (kind : Kind) :
    invoke heap true owner (method kind) = some (iterator kind) ∧
    inherited (iterator kind).active (iterator kind).id = true ∧
    (iterator kind).active.cursor.source = some owner ∧
    (iterator kind).active.cursor.index = 0 ∧ (method kind).kind = kind := by
  cases kind <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

structure Region where
  offset : Nat
  count : Option Nat
  deriving Repr, Lean.ToExpr

def Region.endPos (r : Region) := r.offset + r.count.getD 0
def Region.length (r : Region) (n : Nat) :=
  if r.endPos ≤ n then some (r.count.getD (n-r.offset)) else none
def Region.view (r : Region) (e : Element) : View := ⟨e,0,r.offset*e.bytes,r.count⟩
def Region.record (r : Region) (e : Element) (b : Block) : Witness :=
  ⟨owner,r.view e,.live b.size⟩

variable {r : Region} {n i m : Nat} {e : Element} {le : Bool} {s : Buffer} {b : Block}

theorem scaled (e : Element) : n*e.bytes ≤ m*e.bytes ↔ n ≤ m :=
  ⟨fun ok => Nat.le_of_mul_le_mul_right ok e.positive,Nat.mul_le_mul_right _⟩

theorem fits (r : Region) (e : Element) (n : Nat) :
    (r.view e).Fits (n*e.bytes) ↔ r.endPos ≤ n := by
  cases len : r.count with
  | none =>
    rw [TypedArrays.tracking_iff (show (r.view e).fixed = none from len)]
    unfold Region.endPos
    rw [len]
    exact scaled e
  | some m =>
    rw [TypedArrays.fixed_iff (show (r.view e).fixed = some m from len)]
    unfold Region.endPos
    rw [len]
    change r.offset*e.bytes + m*e.bytes ≤ n*e.bytes ↔ r.offset+m ≤ n
    rw [← Nat.add_mul]
    exact scaled e

theorem construct (ok : r.endPos ≤ n) (e : Element) :
    (r.view e).offset % e.bytes = 0 ∧ (r.view e).Fits (n*e.bytes) :=
  ⟨Nat.mul_mod_left _ _,(fits r e n).mpr ok⟩

theorem bounds (image : Image e le s b) :
    (r.record e b).outOfBounds = false ↔ r.endPos ≤ s.size := by
  rw [Region.record,image.size,TypedArrays.live_iff,fits]

theorem measured (image : Image e le s b) :
    (r.record e b).length = r.length s.size := by
  by_cases ok : r.endPos ≤ s.size
  · rw [Region.length,ite_eq_left ok,Region.record,image.size,
      TypedArrays.live_length ((fits r e _).mpr ok)]
    change some (r.count.getD ((s.size*e.bytes - r.offset*e.bytes) / e.bytes)) = _
    rw [← Nat.sub_mul,Nat.mul_div_cancel _ e.positive]
  · have bad : (r.record e b).outOfBounds = true := by
      cases eq : (r.record e b).outOfBounds with
      | false => exact False.elim (ok ((bounds image).mp eq))
      | true => rfl
    rw [Region.length,ite_eq_right ok,(TypedArrays.out_of_bounds bad).1]

theorem room (valid : r.length n = some m) : r.offset + m ≤ n := by
  unfold Region.length at valid
  split at valid
  next small =>
    cases valid
    unfold Region.endPos at small
    cases k : r.count <;> rw [k] at small
    · exact Nat.le_of_eq (Nat.add_sub_of_le (show r.offset ≤ n from small))
    · exact small
  · cases valid

theorem limit (image : Image e le s b) (valid : r.length s.size = some m) :
    m ≤ ArraySearch.limit :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (room valid))
    (Nat.le_trans image.bound (by decide))
end JsProof.Test262.IteratorResize
