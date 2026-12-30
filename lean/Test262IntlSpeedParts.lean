import Test262IntlSignPartsObserved
import ObjectIntlSpeedPattern

/-!
The common verifyFormatParts helper reads two distinct arrays,
compares their lengths and reads both record fields for each part.
The proof is independent of how the locale positions its unit labels.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSpeed
open Values Objects


open Intl.Sign (Parts)
open Intl.SignParts (rows left right final ArraysReady)
open Intl.Speed
open IntlLanguageTags (Size)
open IntlSignParts (Compared)

def Observed (ps : Parts) :=
  let xs := rows ps
  let h := final xs
  let a := left true xs
  let b := right true xs
  ArraysReady h a b xs ∧ ∀ call,
    Size call h a xs.length ∧ Size call h b xs.length ∧ Compared call h a b xs.length 0 xs

theorem observed (l u w x sp) : Observed (parts l u w x sp) := by
  have built := Intl.SignParts.arrays true (rows (parts l u w x sp))
  have count : (rows (parts l u w x sp)).length ≤ Arrays.maxLength := by
    rw [rows,List.length_map]
    exact Nat.le_trans (bounded _ _ _ _ _) (by decide)
  refine ⟨built,?_⟩
  intro call
  obtain ⟨a,b,c⟩ := IntlRelativeMatch.compare built.proto count built.actual built.expected call
  exact ⟨a,b,IntlSignParts.project c⟩

end JsProof.Test262.IntlSpeed
