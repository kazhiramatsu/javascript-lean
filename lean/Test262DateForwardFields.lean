import ObjectDateNumber

/-!
Seven simple parameters are used once in declaration order. Missing
actuals initialize parameters to undefined. Reading every parameter
therefore supplies seven arguments even when fewer were received.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateForward
open Objects Objects.Dates

def fill (present : Int → α) (absent : α) : Nat → List Int → List α
  | 0,_ => []
  | n+1,[] => absent :: fill present absent n []
  | n+1,x::xs => present x :: fill present absent n xs

def argument (x : Int) := (Epoch.finite x).value
def small (x : Int) := (Epoch.finite x).safe

def actuals := fill argument (.primitive .undef)
def numbers := fill Epoch.finite .invalid

theorem complete (p : Int → α) (u : α) (k : Nat) (xs : List Int) :
    (fill p u k xs).length = k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs <;> rw [fill,List.length_cons,ih]

theorem missing (p : Int → α) (u : α) (k : Nat) {xs : List Int} (short : xs.length ≤ k) :
    fill p u (k+1) xs = fill p u k xs ++ [u] := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons => cases short
  | succ k ih =>
    cases xs with
    | nil => exact congrArg (u :: ·) (ih (xs := []) (Nat.zero_le _))
    | cons x ys => exact congrArg (p x :: ·) (ih (Nat.le_of_succ_le_succ short))

theorem converted (w : World S) (k : Nat) {xs : List Int} (safe : xs.all small = true) :
    Converts numeric (actuals k xs) w (.normal (numbers k xs)) w := by
  induction k generalizing xs with
  | zero => exact .done
  | succ k ih =>
    cases xs with
    | nil => exact .more rfl (ih (xs := []) rfl)
    | cons n ns =>
      rw [List.all_cons,Bool.and_eq_true] at safe
      exact .more (numeric_exact (x := .finite n) safe.1 w) (ih safe.2)

/-- Non-finite milliseconds suffice for MakeTime to give NaN.
MakeDate, UTC and TimeClip then preserve NaN without an offset query. -/
inductive Calendar : List Epoch → Epoch → Prop where
  | invalidTime : Calendar [y,m,d,h,n,s,.invalid] .invalid

theorem invalid (xs : List Epoch) (arity : xs.length = 6) :
    Calendar (xs ++ [.invalid]) .invalid := by
  match xs with
  | _::_::_::_::_::_::[] => exact .invalidTime
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_ =>
    cases arity

structure Forward (w : World S) (xs : List Int) : Prop where
  arity : (actuals 7 xs).length = 7
  explicit : actuals 7 xs = actuals 6 xs ++ [.primitive .undef]
  converted : Converts numeric (actuals 7 xs) w (.normal (numbers 7 xs)) w
  invalid : Calendar (numbers 7 xs) .invalid

theorem forwarded (w : World S) {xs : List Int} (short : xs.length ≤ 6)
    (safe : xs.all small = true) : Forward w xs := by
  refine ⟨complete ..,missing _ _ 6 short,converted _ _ safe,?_⟩
  rw [numbers,missing _ _ 6 short]
  exact invalid _ (complete ..)

end JsProof.Test262.DateForward
