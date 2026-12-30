import Test262PromiseDictionarySyntax
import Test262GeneratorMetaRealm

/-!
Keys occupy list positions before callbacks execute. A missing slot value models an unfired AlreadyCalled cell and is distinct from the JavaScript value undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryLedger
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
structure Entry where
  name : Key
  value : Option V := none
  deriving DecidableEq, Repr

abbrev Slots := List Entry

def holes : Slots → Nat
  | [] => 0
  | ⟨_,none⟩::xs => holes xs + 1
  | ⟨_,some _⟩::xs => holes xs

def locate : Slots → Nat → Option Entry
  | [],_ => none
  | x::_,0 => some x
  | _::xs,i+1 => locate xs i

def fill : Slots → Nat → V → Slots
  | [],_,_ => []
  | x::xs,0,v => {x with value:=some v}::xs
  | x::xs,i+1,v => x::fill xs i v

theorem filled_keys (xs : Slots) (i : Nat) (v : V) :
    (fill xs i v).map Entry.name = xs.map Entry.name := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (List.cons x.name) (ih i)

theorem filled_at {xs : Slots} {i : Nat} {key : Key} (v : V)
    (slot : locate xs i = some ⟨key,none⟩) :
    locate (fill xs i v) i = some ⟨key,some v⟩ ∧
    holes xs = holes (fill xs i v) + 1 := by
  induction xs generalizing i with
  | nil => cases slot
  | cons x xs ih =>
    cases i with
    | zero =>
      change some x = _ at slot
      cases slot
      exact ⟨rfl,rfl⟩
    | succ i =>
      have both := ih slot
      refine ⟨both.1,?_⟩
      obtain ⟨k,old⟩ := x
      cases old with
      | none => exact congrArg Nat.succ both.2
      | some _ => exact both.2

theorem filled_other (xs : Slots) {i j : Nat} (v : V) (ne : i ≠ j) :
    locate (fill xs i v) j = locate xs j := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => cases j with
      | zero => exact (ne rfl).elim
      | succ j => rfl
    | succ i => cases j with
      | zero => rfl
      | succ j => exact ih (fun h => ne (congrArg Nat.succ h))

theorem append_hole (xs : Slots) (k : Key) :
    holes (xs ++ [⟨k,none⟩]) = holes xs + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨name,value⟩ := x
    cases value with
    | none => exact congrArg Nat.succ ih
    | some _ => exact ih

theorem append_fresh (xs : Slots) (k : Key) :
    locate (xs ++ [⟨k,none⟩]) xs.length = some ⟨k,none⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem append_preserves {xs : Slots} {i : Nat} {e : Entry} (ys : Slots)
    (slot : locate xs i = some e) : locate (xs ++ ys) i = some e := by
  induction xs generalizing i with
  | nil => cases slot
  | cons x xs ih =>
    cases i with
    | zero => exact slot
    | succ i => exact ih slot

theorem no_holes {xs : Slots} (ok : holes xs = 0) {i : Nat} {e : Entry}
    (seen : locate xs i = some e) : ∃ v, e.value = some v := by
  induction xs generalizing i with
  | nil => cases seen
  | cons x xs ih =>
    obtain ⟨k,old⟩ := x
    cases old with
    | none => cases ok
    | some v =>
      cases i with
      | zero => cases seen; exact ⟨v,rfl⟩
      | succ i => exact ih ok seen
end JsProof.Test262.PromiseDictionaryLedger
