import Test262IntlSignPartsObserved

/-!
Both comparison helpers are used on ordinary dense arrays of fresh
two-property records. In deepEqual.js the array branch reads length
then each pair and the record branch compares sorted enumerable keys.
Here type precedes value and all the leaves are primitive strings.
The cache never needs to traverse a cycle.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPrecisionParts
open Values Objects


open Intl.SignParts (left right rows final ArraysReady record)
open Intl.Sign (Parts Piece)
open Intl.Relative (Memory typeKey valueKey text)
open IntlLanguageTags (Size)

structure Record (ps : Piece) : Prop where
  keys : (record ps).view.ownKeys = [typeKey,valueKey]
  first : (record ps).view.own typeKey = some (.fresh (text ps.1))
  second : (record ps).view.own valueKey = some (.fresh (text ps.2))
  parent : (record ps).view.prototype = some 0
  iterator : (record ps).view.own (.symbol 1) = none
  tag : (record ps).view.own (.symbol 0) = none

theorem leaves (ps : Piece) : Record ps := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive Structural (call : Calls Unit) (h : Memory) (a b n : Nat) :
    Nat → Parts → Prop where
  | done : Size call h a n → (Number.ofNat k).lt (.ofNat n) = false →
      Structural call h a b n k []
  | entry {p : Piece} : Size call h a n → (Number.ofNat k).lt (.ofNat n) = true →
      Record p →
      IntlSignParts.Deref call h a k typeKey p.1 → IntlSignParts.Deref call h b k typeKey p.1 →
      IntlSignParts.Deref call h a k valueKey p.2 → IntlSignParts.Deref call h b k valueKey p.2 →
      IntlLanguageTags.increment (.ofNat k) = some (.ofNat (k+1)) →
      Structural call h a b n (k+1) ps → Structural call h a b n k (p::ps)

theorem compared {call h a b n k ps}
    (steps : IntlSignParts.Compared call h a b n k (rows ps)) :
    Structural call h a b n k ps := by
  induction ps generalizing k with
  | nil =>
    cases steps with
    | done len endAt => exact .done len endAt
  | cons p ps ih =>
    cases steps with
    | step len lt ta tb va vb inc tail => exact .entry len lt (leaves p) ta tb va vb inc (ih tail)

def Matched (deep : Bool) (ps : Parts) :=
  let xs := rows ps
  let h := final xs
  let a := left false xs
  let b := right false xs
  ArraysReady h a b xs ∧ ∀ call, Size call h a xs.length ∧ Size call h b xs.length ∧
    if deep then Structural call h a b xs.length 0 ps
    else IntlSignParts.Compared call h a b xs.length 0 xs

theorem matched (deep : Bool) {ps : Parts} (len : ps.length ≤ 8) : Matched deep ps := by
  have built := Intl.SignParts.arrays false (rows ps)
  have count : (rows ps).length ≤ Arrays.maxLength := by
    rw [rows,List.length_map]
    exact Nat.le_trans len (by decide)
  refine ⟨built,?_⟩
  intro call
  obtain ⟨a,b,c⟩ := IntlRelativeMatch.compare built.proto count built.actual built.expected call
  refine ⟨a,b,?_⟩
  cases deep
  · exact IntlSignParts.project c
  · exact compared (IntlSignParts.project c)

end JsProof.Test262.IntlPrecisionParts
