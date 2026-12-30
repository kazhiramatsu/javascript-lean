import ObjectIntlRelativeArray
import Test262IntlLanguageTagsLoop

/-!
Both arrays live in the same heap. The for loop tests the left
length on every iteration, retrieves the two actual elements and
reads three fields from each. Advance the counter by the binary64
increment at every step, up to the largest possible array length.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativeMatch
open Values Objects


open Intl.Relative (Memory Part Fields Cells Built)
open ArrayCallback.Dense (base buffer data Suffix start)
open Intl.Locales (present)
open IntlLanguageTags (Size increment increases)

inductive Compared (call : Calls Unit) (h : Memory) (a b n : Nat) :
    Nat → List Part → Prop where
  | stop : Size call h a n → (Number.ofNat k).lt (.ofNat n) = false → Compared call h a b n k []
  | step : Size call h a n → (Number.ofNat k).lt (.ofNat n) = true →
      (base call).get h a (Assign.indexKey k) = some (.normal x,h) →
      (base call).get h b (Assign.indexKey k) = some (.normal y,h) →
      Fields call h x p → Fields call h y p →
      increment (.ofNat k) = some (.ofNat (k+1)) →
      Compared call h a b n (k+1) ps → Compared call h a b n k (p::ps)

variable {a b k : Nat} {h : Memory} {xs ys vs ws : List Objects.Value} {ps : List Part}

theorem visits (call : Calls Unit) (parent : h.node 0 = some {})
    (left : h.node a = some (buffer (some 1) xs))
    (right : h.node b = some (buffer (some 1) ys))
    (bound : xs.length ≤ Arrays.maxLength) (same : ys.length = xs.length)
    (s : Suffix xs k vs) (t : Suffix ys k ws) (l : Cells h vs ps) (r : Cells h ws ps) :
    Compared call h a b xs.length k ps := by
  have small : xs.length ≤ 2^53 := Nat.le_trans bound (by decide)
  have length : Size call h a xs.length := (data call left (key:=Assign.lengthKey)
    (x:=ArrayCallback.indexValue xs.length) (w:=true) (c:=false) (e:=false) rfl).2
  induction l generalizing k ws with
  | nil =>
    have eq : k = xs.length := s.1
    refine .stop length ?_
    rw [eq,Number.natural_lt small small,decide_eq_false (Nat.lt_irrefl _)]
  | cons nx _ ih =>
    cases r with
    | cons ny rest =>
      obtain ⟨below,hit,more⟩ := s.next
      obtain ⟨below',hit',more'⟩ := t.next
      have bound' : ys.length ≤ Arrays.maxLength := same ▸ bound
      refine .step length ?_ (present call left bound below hit).get
        (present call right bound' below' hit').get (Part.fields parent nx call)
        (Part.fields parent ny call) (increases (Nat.le_trans below small)) (ih more more' rest)
      rw [Number.natural_lt (Nat.le_trans (Nat.le_of_lt below) small) small]
      exact decide_eq_true below

def Match (h : Memory) (a b : Nat) (ps : List Part) :=
  ∀ call, Size call h a ps.length ∧ Size call h b ps.length ∧ Compared call h a b ps.length 0 ps

theorem compare (parent : h.node 0 = some {}) (bound : ps.length ≤ Arrays.maxLength)
    (l : Built h a xs ps) (r : Built h b ys ps) : Match h a b ps := by
  intro call
  have left : Size call h a xs.length := (data call l.array (key:=Assign.lengthKey)
    (x:=ArrayCallback.indexValue xs.length) (w:=true) (c:=false) (e:=false) rfl).2
  have right : Size call h b ys.length := (data call r.array (key:=Assign.lengthKey)
    (x:=ArrayCallback.indexValue ys.length) (w:=true) (c:=false) (e:=false) rfl).2
  have walk := visits call parent l.array r.array (l.length.symm ▸ bound) (r.length.trans l.length.symm)
    (start _) (start _) l.rows r.rows
  rw [l.length] at left walk
  rw [r.length] at right
  exact ⟨left,right,walk⟩

end JsProof.Test262.IntlRelativeMatch
