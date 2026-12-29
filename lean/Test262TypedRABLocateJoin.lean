import Test262TypedRABLocateSearch
import ObjectTypedJoin

/-!
ECMA-262 (2025) §23.2.3.18. The default separator is comma. This
specialization avoids constructing a synthetic object length. Its scan
is exactly the typed call performed on the current physical witness.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABLocate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory initial emitted atIndex concrete projected)
open IteratorStable (Setup Action Engine)
open IteratorLocate (Raw Call Line)
open ArraySearch (Method)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site name)
open IteratorLocate (formatOps)

def scan (r : Region) (s : Buffer) (big : Bool) : Option (Outcome State Text) :=
  match r.length s.size with
  | none => some (.typeError,initial)
  | some n => ArrayJoin.scan (formatOps r s big) ⟨owner,n,[44]⟩ initial 0 [] n

def join (r : Region) (s : Buffer) (big : Bool) (expected : Text) (raises : Bool) : Bool :=
  match scan r s big with
  | none => false
  | some (actual,_) => decide (actual = expect raises expected)

variable {r : Region} {s : Buffer} {e : Element} {le : Bool} {b : Block}
  {raises : Bool} {v : Text}

theorem witness (image : Image e le s b) (r : Region) :
    TypedArrays.Join.run (formatOps r s (format e).big) (r.record e b) initial .undef =
      scan r s (format e).big := by
  rw [TypedArrays.Join.run,IteratorResize.measured image,scan]
  cases r.length s.size <;> rfl

def Joined (r : Region) (s : Buffer) (e : Element) (b : Block) (expected : Text)
    (raises : Bool) :=
  ∃ t, TypedArrays.Join.Joined (formatOps r s (format e).big) (r.record e b)
    initial .undef (expect raises expected,t)

theorem joined (image : Image e le s b) (ok : join r s (format e).big v raises = true) :
    Joined r s e b v raises := by
  rw [join] at ok
  cases run : scan r s (format e).big with
  | none => rw [run] at ok;cases ok
  | some pair =>
    obtain ⟨actual,t⟩ := pair
    rw [run] at ok
    refine ⟨t,TypedArrays.Join.joined_iff.mp ?_⟩
    rw [witness image,run]
    have eq : actual = expect raises v := of_decide_eq_true ok
    rw [eq]
end JsProof.Test262.TypedRABLocate
