import ObjectIntlSignPartsBound
import Test262IntlRelativeMatchLoop

/-!
Project the dense-array comparison to exactly the two fields the local
verifyFormatParts helper uses. Indexed reads are repeated for each field.
The successful comparison has no unit-property access or conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSignParts
open Values Objects


open Intl.Relative (Memory Part typeKey valueKey text)
open Intl.Sign (Parts Data Style Operand Display partition)
open Intl.SignParts (rows ArraysReady left right final)
open IntlLanguageTags (Size increment)
open ArrayCallback.Dense (base)

def Deref (call : Calls Unit) (h : Memory) (a k : Nat) (key : Key) (v : Text) :=
  ∃ i, (base call).get h a (Assign.indexKey k) = some (.normal (.object i),h) ∧
    Get call h i key (.object i) 2 (.normal (text v),h)

inductive Compared (call : Calls Unit) (h : Memory) (a b n : Nat) :
    Nat → List Part → Prop where
  | done : Size call h a n → (Number.ofNat k).lt (.ofNat n) = false → Compared call h a b n k []
  | step {p : Part} : Size call h a n → (Number.ofNat k).lt (.ofNat n) = true →
      Deref call h a k typeKey p.kind → Deref call h b k typeKey p.kind →
      Deref call h a k valueKey p.value → Deref call h b k valueKey p.value →
      increment (.ofNat k) = some (.ofNat (k+1)) →
      Compared call h a b n (k+1) ps → Compared call h a b n k (p::ps)

theorem project {call h a b n k ps} (valid : IntlRelativeMatch.Compared call h a b n k ps) :
    Compared call h a b n k ps := by
  induction valid with
  | stop len done => exact .done len done
  | step len pos first second x y next _ ih =>
    obtain ⟨i,rfl,t,v,_⟩ := x.read
    obtain ⟨j,rfl,u,w,_⟩ := y.read
    exact .step len pos ⟨i,first,t⟩ ⟨j,second,u⟩ ⟨i,first,v⟩ ⟨j,second,w⟩ next ih

structure Observed (table : Bool) (d : Data) (s : Style) (m : Display) (x : Operand)
    (answer : Parts) : Prop where
  correct : partition d s m x = answer
  tests : let ps := rows answer
    let h := final ps
    let a := left table ps
    let b := right table ps
    ArraysReady h a b ps ∧ ∀ call,
      Size call h a ps.length ∧ Size call h b ps.length ∧ Compared call h a b ps.length 0 ps

theorem observed (table d s m x) :
    Observed table d s m x (partition d s m x) := by
  have built := Intl.SignParts.arrays table (rows (partition d s m x))
  refine ⟨rfl,built,?_⟩
  intro call
  obtain ⟨a,b,c⟩ := IntlRelativeMatch.compare built.proto
    (Intl.SignParts.bounded d s m x) built.actual built.expected call
  exact ⟨a,b,project c⟩

end JsProof.Test262.IntlSignParts
