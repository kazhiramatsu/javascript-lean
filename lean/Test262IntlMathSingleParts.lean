import Test262IntlRelativeMatchLoop
import ObjectIntlSignPartsArrays
import ObjectIntlMathSingle

/-!
The table helper tests expected.length and fetches both indices again for value. The default-parameter helper tests parts1.length and keeps the part objects in locals. Both projections omit unit fields.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlMathSingle
open Values Objects


open Intl.Relative (Memory Part typeKey valueKey text)
open Intl.SignParts (ArraysReady left right final)
open Intl.MathSingle (Pattern)
open IntlLanguageTags (Size increment)
open ArrayCallback.Dense (base)

def ReadAt (call : Calls Unit) (h : Memory) (a k i : Nat) :=
  (base call).get h a (Assign.indexKey k) = some (.normal (.object i),h)

def Repeated (twice : Bool) (call : Calls Unit) (h : Memory) (a k i : Nat) :=
  if twice then ReadAt call h a k i else True

inductive Compared (twice : Bool) (call : Calls Unit) (h : Memory) (a b n : Nat) :
    Nat → List Part → Prop where
  | done : Size call h (if twice then b else a) n → (Number.ofNat k).lt (.ofNat n) = false →
      Compared twice call h a b n k []
  | step {p : Part} : Size call h (if twice then b else a) n →
      (Number.ofNat k).lt (.ofNat n) = true →
      ReadAt call h a k i → ReadAt call h b k j →
      Get call h i typeKey (.object i) 2 (.normal (text p.kind),h) →
      Get call h j typeKey (.object j) 2 (.normal (text p.kind),h) →
      Repeated twice call h a k i → Repeated twice call h b k j →
      Get call h i valueKey (.object i) 2 (.normal (text p.value),h) →
      Get call h j valueKey (.object j) 2 (.normal (text p.value),h) →
      increment (.ofNat k) = some (.ofNat (k+1)) →
      Compared twice call h a b n (k+1) ps → Compared twice call h a b n k (p::ps)

theorem again {call h a k i} (ok : ReadAt call h a k i) (twice) :
    Repeated twice call h a k i := by
  cases twice
  · exact True.intro
  · exact ok

theorem project {call h a b n k ps} (valid : IntlRelativeMatch.Compared call h a b n k ps)
    (twice : Bool) (other : Size call h b n) :
    Compared twice call h a b n k ps := by
  induction valid with
  | stop len done => exact .done (by cases twice;exact len;exact other) done
  | step len pos first second x y next _ ih =>
    obtain ⟨i,rfl,t,v,_⟩ := x.read
    obtain ⟨j,rfl,u,w,_⟩ := y.read
    exact .step (by cases twice;exact len;exact other) pos first second t u
      (again first _) (again second _) v w next ih

def Observed (twice : Bool) (ps : List Part) :=
  let h := final ps
  let a := left false ps
  let b := right false ps
  ArraysReady h a b ps ∧ ∀ call,
    Size call h a ps.length ∧ Size call h b ps.length ∧ Compared twice call h a b ps.length 0 ps

theorem observed (data : Pattern) (amount) (twice) :
    Observed twice ((data.partition amount).map Intl.MathRange.record) := by
  let ps := (data.partition amount).map Intl.MathRange.record
  have built := Intl.SignParts.arrays false ps
  have lim : ps.length ≤ Arrays.maxLength := by rw [List.length_map];exact data.fits _
  refine ⟨built,?_⟩
  intro call
  obtain ⟨a,b,c⟩ := IntlRelativeMatch.compare built.proto lim built.actual built.expected call
  exact ⟨a,b,project c twice b⟩

end JsProof.Test262.IntlMathSingle
