import Test262TypedLocaleResizeRead
import Test262TypedLocaleResizeDigits
import Test262TypedLocaleFormatLiteral

/-!
The expected list uses ordinary addition, not locale-dependent
formatting. The helper discovers the separator with its own two-slot
literal. Only the comparison requires a host spelling assumption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open TypedArrays.Locale (Ran from_pieces)
open ArrayJoin (render Picks)
open TypedLocaleFormat.Literal (ReadsSeparator reads textValue)
open IteratorResizeCallback (emitted atIndex cells concrete projected)
open Resizable (Block)

structure Locale where
  separator : Text
  valid : Text.Representable separator
  short : separator.length ≤ 128
  format : V → Text

def Agrees (locale : Locale) :=
  ∀ (big : Bool) (n : Nat), n < 11 → locale.format (emitted big n) = decimal n

def plain : Cell → Text
  | none => []
  | some n => decimal n

def piece (sep : Text) (acc : Text) : Expected → Text
  | [] => acc
  | [x] => acc ++ plain x
  | x::y::xs => piece sep (acc ++ (plain x ++ sep)) (y::xs)

def result (sep : Text) (xs : Expected) := piece sep [] xs

theorem join_cons (sep acc : Text) (k : Nat) (x : Cell) (xs : Expected) :
    render sep k acc ((x::xs).map plain) =
      piece sep (if k = 0 then acc else acc ++ sep) (x::xs) := by
  induction xs generalizing k x acc with
  | nil => rfl
  | cons y rest ih =>
    rw [List.map_cons,render,ih,piece]
    exact congrArg (fun a => piece sep a (y::rest)) (List.append_assoc _ _ _)

theorem joined (sep : Text) (xs : Expected) :
    render sep 0 [] (xs.map plain) = result sep xs := by
  cases xs with
  | nil => rfl
  | cons x xs => exact join_cons _ _ _ x xs

theorem plain_limit (x : Cell) : (plain x).length ≤ 2 := by
  cases x with
  | none => decide
  | some n =>
    rw [plain,decimal]
    split <;> simp only [List.length_cons,List.length_nil] <;> decide

theorem bound (sep : Text) (small : sep.length ≤ 128) (acc : Text) (xs : Expected) :
    (piece sep acc xs).length ≤ acc.length + 130 * xs.length := by
  induction xs generalizing acc with
  | nil => rw [piece,List.length_nil,Nat.mul_zero];exact Nat.le_refl _
  | cons x xs ih =>
    cases xs with
    | nil =>
      rw [piece,List.length_append]
      exact Nat.add_le_add_left (Nat.le_trans (plain_limit x) (show 2 ≤ 130 by decide)) _
    | cons y rest =>
      rw [piece,List.length_cons,Nat.mul_succ,Nat.add_comm (_ * _) 130,← Nat.add_assoc]
      apply Nat.le_trans (ih _)
      rw [List.length_append,List.length_append]
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add (plain_limit x) small) _) _

theorem room (locale : Locale) {xs : Expected} (count : xs.length ≤ 8) :
    (render locale.separator 0 [] (xs.map plain)).length ≤ 9007199254740991 := by
  rw [joined]
  have size := bound locale.separator locale.short [] xs
  rw [List.length_nil,Nat.zero_add] at size
  exact Nat.le_trans size (Nat.le_trans (Nat.mul_le_mul_left 130 count) (by decide))

def converts : Cell → Prop
  | none => True
  | some n => NumberText.render (.ofNat n) = some (decimal n)

structure ExpectedResult (locale : Locale) (xs : Expected) : Prop where
  separator : ReadsSeparator locale.separator
  terms : ∀ v ∈ xs, converts v
  text : render locale.separator 0 [] (xs.map plain) = result locale.separator xs
  fits : (render locale.separator 0 [] (xs.map plain)).length ≤ 9007199254740991
end JsProof.Test262.TypedLocaleResize
