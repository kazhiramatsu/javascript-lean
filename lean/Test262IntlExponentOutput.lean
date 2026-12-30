import Test262IntlSignPartsObserved
import Test262IntlExponentAnswer

/-!
Shared target of number-notation scripts. The string accessor must produce
a bound function with the right receiver. The parts method must produce a
fresh dense array that passes every assertion in the local helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlExponent
open Values Objects


open Intl.Sign (Parts)
open Intl.SignParts (rows ArraysReady left right final)
open Intl.Bound (State create getter)
open IntlLanguageTags (Size)
open IntlSignParts (Compared project)

def BoundGetter :=
  ∀ (h : State) proto fn legacy fallback,
  let (i,start) := create .number proto h
  ∃ k t, getter .number fn legacy fallback (.object i) start =
      (.normal (.object k),t) ∧
    start.node k = none ∧ t.extra.captures k = some (.number,i) ∧
    ∀ mode other, getter .number fn mode other (.object i) t = (.normal (.object k),t)

def Checked (table : Bool) (xs : Parts) :=
  let ps := rows xs
  let h := final ps
  let a := left table ps
  let b := right table ps
  ArraysReady h a b ps ∧ ∀ call,
    Size call h a ps.length ∧ Size call h b ps.length ∧ Compared call h a b ps.length 0 ps

inductive Observed (table : Bool) (xs : Parts) : Bool → Answer → Prop where
  | string : BoundGetter → Observed table xs false (.string (xs.flatMap Prod.snd))
  | array : Checked table xs → Observed table xs true (.array xs)

theorem observed (table parts : Bool) (xs : Parts) (small : (rows xs).length ≤ Arrays.maxLength) :
    Observed table xs parts (answer parts xs) := by
  cases parts with
  | false => exact .string Intl.Sign.captured
  | true =>
    have built := Intl.SignParts.arrays table (rows xs)
    refine .array ⟨built,?_⟩
    intro call
    obtain ⟨a,b,c⟩ := IntlRelativeMatch.compare built.proto small built.actual built.expected call
    exact ⟨a,b,project c⟩

end JsProof.Test262.IntlExponent
