import ObjectArrayJoinDense
import Test262TypedLocaleResizeString
import Test262TypedLocaleResizeSyntax

/-!
Evaluate the stock helper's list.join(separator), including the Get
of length, ordinary own-index descriptors and numeric conversion.
The primitive list is isolated from the resizable backing store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open TypedLocaleResize (Cell Expected Hook Command)
open Resizable (Block)
open ArrayJoin (Picks render)

open TypedLocaleResize (Locale plain result ExpectedResult converts)
open TypedLocaleFormat.Literal (textValue)
open ArrayJoin (item Aligned)
namespace Stock

def embed : Cell → V
  | none => textValue []
  | some n => TypedArrayBrands.number n

def text (h : Heap Unit) : V → Option (Outcome Unit Text)
  | .primitive (.text s) => some (.normal s,h)
  | .primitive (.number n) => do return (.normal (← NumberText.render n),h)
  | _ => none

def start : Heap Unit := ⟨[],()⟩

def ops (xs : Expected) : ArrayJoin.Ops Unit :=
  ⟨ArrayJoin.Dense.base (ArrayJoin.Dense.array embed xs) 0,text⟩

def Joined (locale : Locale) (xs : Expected) :=
  ArrayJoin.Executes (ops xs) start (.object 0) (textValue locale.separator)
    (.normal (result locale.separator xs),start) xs.length

variable {x : Cell} {y : Text} {xs : Expected} {i : Nat} {locale : Locale}

theorem sample (hit : item (xs.map plain) i = some y) :
    ∃ c ∈ xs, item xs i = some c ∧ y = plain c := by
  induction xs generalizing i with
  | nil => cases hit
  | cons x xs ih =>
    cases i with
    | zero => cases hit;exact ⟨x,.head _,rfl,rfl⟩
    | succ i =>
      obtain ⟨c,mem,atI,eq⟩ := ih (i:=i) hit
      exact ⟨c,.tail _ mem,atI,eq⟩

theorem converted (ok : converts x) :
    ArrayJoin.element (ops xs) start (embed x) = some (.normal (plain x),start) := by
  cases x with
  | none => rfl
  | some n =>
    change NumberText.render (.ofNat n) = _ at ok
    change text start (.primitive (.number (.ofNat n))) = _
    rw [text,ok];rfl

theorem join (ok : ExpectedResult locale xs) (size : xs.length ≤ 8) : Joined locale xs := by
  have limit : xs.length ≤ Arrays.maxLength := Nat.le_trans size (by decide)
  have row : Aligned (ops xs) start 0 0 (xs.map plain) := by
    intro j y atJ
    obtain ⟨x,mem,hit,rfl⟩ := sample atJ
    rw [Nat.zero_add]
    exact ⟨ArrayJoin.read_normal.mpr ⟨_,_,ArrayJoin.Dense.indexed embed limit hit 0 start,
      converted (ok.terms x mem)⟩,Nat.le_trans (TypedLocaleResize.plain_limit x) (by decide)⟩
  have small : (xs.map plain).length ≤ 10 := by
    rw [List.length_map]
    exact Nat.le_trans size (by decide)
  have done := row.begin locale.short small
  rw [List.length_map,ok.text] at done
  exact .ready (p:=⟨0,xs.length,locale.separator⟩)
    (ArrayJoin.Dense.prepared embed limit 0 text rfl) done

end Stock
end JsProof.Test262.ArrayLocaleResize
