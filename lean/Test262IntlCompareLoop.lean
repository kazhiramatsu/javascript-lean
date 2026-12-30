import Test262IntlCompareCell

/-!
Two nested indexed loops. Each condition, including termination, reads array length from the current heap. Increment uses binary64 arithmetic and the complete nested run preserves the order of every fallback and user call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCompare
open Values Objects


open Intl.Compare (Comparator)
open IntlLanguageTags (Size increment increases)

abbrev Body := Cell → Trace → Trace → Prop

inductive Loop (left : Bool) (id : Nat) (P : Body) : List Cell → Nat → Trace → Trace → Prop where
  | stop : Size noCall (scene left h) id 4 → (Number.ofNat k).lt (.ofNat 4) = false →
      Loop left id P [] k h h
  | step {x : Cell} : x.index = k → Size noCall (scene left h) id 4 →
      (Number.ofNat k).lt (.ofNat 4) = true → P x h t →
      increment (.ofNat k) = some (.ofNat (k+1)) →
      Loop left id P rest (k+1) t u → Loop left id P (x::rest) k h u

def block (f : Cell → Trace → Trace) (h : Trace) := cells.foldl (fun t x => f x t) h

theorem lt {k : Nat} (ok : k < 4) :
    (Number.ofNat k).lt (.ofNat 4) = true := by
  have small : 4 ≤ 2^53 := by decide
  rw [Number.natural_lt (Nat.le_trans (Nat.le_of_lt ok) small) small]
  exact decide_eq_true ok

theorem done : (Number.ofNat 4).lt (.ofNat 4) = false := by
  rw [Number.natural_lt (by decide) (by decide)];decide

theorem cycle {left id P} (sizes : ∀ h, Size noCall (scene left h) id 4)
    (f : Cell → Trace → Trace) (acts : ∀ x h, P x h (f x h)) (h) :
    Loop left id P cells 0 h (block f h) :=
  .step rfl (sizes _) (lt (by decide)) (acts _ _) (increases (by decide))
    (.step rfl (sizes _) (lt (by decide)) (acts _ _) (increases (by decide))
      (.step rfl (sizes _) (lt (by decide)) (acts _ _) (increases (by decide))
        (.step rfl (sizes _) (lt (by decide)) (acts _ _) (increases (by decide))
          (.stop (sizes _) done))))

def row (left : Bool) (cmp : Comparator) : Body := fun x =>
  Loop left 5 (Compared left cmp x) cells 0

def expected := List.replicate 4 [Effect.user,.fallback,.user] |>.flatten

def Iterated (left : Bool) := ∀ cmp, Separates cmp → Loop left 4 (row left cmp) cells 0 [] expected

theorem iterated (left : Bool) : Iterated left := by
  intro cmp sep
  have inner (x h) : row left cmp x h (block (finish left x) h) :=
    cycle (left:=left) (id:=5) (P:=Compared left cmp x) (fun _ => rfl) (finish left x) (compared left sep x) h
  have outer := cycle (left:=left) (id:=4) (fun _ => rfl)
    (fun x => block (finish left x)) inner []
  have eq : block (fun x => block (finish left x)) [] = expected := by cases left <;> rfl
  rw [eq] at outer
  exact outer

end JsProof.Test262.IntlCompare
