import Test262BigIntMethodLoop

/-! Check each assertion in order. The interval case specializes the
raw Number argument using the theorem for exact small radices. A
literal-array iteration visits the given primitive elements in order. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntMethod
open Objects
open Values (Datum Text)
open BigIntWidth (Input)

inductive Visits {A : Type} (P : A → Prop) : List A → Prop where
  | nil : Visits P []
  | cons : P x → Visits P xs → Visits P (x :: xs)

theorem all {A : Type} {P : A → Prop} {test : A → Bool} {xs : List A}
    (each : ∀ x, test x = true → P x) (ok : xs.all test = true) : Visits P xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .cons (each _ ok.1) (ih ok.2)

structure Row where
  input : Int
  expected : Result
  deriving Repr, Lean.ToExpr

def Row.holds (arg : Input) (row : Row) :=
  Called (receiver row.input) .toString arg row.expected

def Row.check (arg : Input) (row : Row) :=
  decide (invoke (receiver row.input) .toString arg = some row.expected)

def Row.interval (n : Nat) (row : Row) : Bool :=
  decide (row.expected = .value (.text (BigIntRadix.render n row.input)))

theorem interval_row (valid : BigIntRadix.Valid n) (ok : Row.interval n row = true) :
    Row.holds (numberArg n) row := by
  rw [Row.interval,decide_eq_true_eq] at ok
  rw [Row.holds,ok]
  exact .display .direct (selected_radix valid) ((BigIntRadix.render_iff valid).mp rfl)

inductive Statement where
  | fixed (x : Receiver) (method : Method) (arg : Input) (expected : Result)
  | typeOf (method : Option Method) (name : Text)
  | interval (lo hi : Nat) (body : List Row)
  | alphabet (lo hi first offset : Nat)
  | each (values : List Datum) (body : List Row)
  deriving Repr, Lean.ToExpr

def Statement.check : Statement → Bool
  | .fixed x m arg expected => decide (invoke x m arg = some expected)
  | .typeOf _ name => decide (name = BigIntWidth.functionText)
  | .interval lo hi body =>
    decide (2 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 36) &&
      loop (fun n => body.all (Row.interval n)) lo (hi+1-lo)
  | .alphabet lo hi first offset =>
    decide (2 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 36) && decide (10 ≤ first ∧ first < lo ∧ offset = 87)
  | .each values body =>
    values.all fun d => body.all (Row.check (.direct (.primitive d)))

def Statement.Holds : Statement → Prop
  | .fixed x m arg expected => Called x m arg expected
  | .typeOf _ name => Intrinsics ∧ name = BigIntWidth.functionText
  | .interval lo hi body => Through (fun i => Visits (Row.holds (numberArg i)) body) hi lo
  | .alphabet lo hi first offset => Through (fun i => UpTo i offset first) hi lo
  | .each values body =>
    Visits (fun d => Visits (Row.holds (.direct (.primitive d))) body) values

theorem uniform {body : Nat → Prop} (max : hi ≤ 36) (left : 2 ≤ i) (remaining : i + n = hi+1)
    (each : ∀ j, i ≤ j → BigIntRadix.Valid j → body j) : Through body hi i := by
  apply through (check := fun _ => true) max remaining left (fun j lo valid _ => each j lo valid)
  clear each remaining left
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [loop,ih]; rfl

theorem statement_ok (s : Statement) (ok : s.check = true) : s.Holds := by
  cases s with
  | fixed => exact invoke_iff.mp (of_decide_eq_true ok)
  | typeOf => exact ⟨intrinsics,of_decide_eq_true ok⟩
  | interval lo hi body =>
    rw [Statement.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact complete_loop ok.1 (fun _ _ valid => all (fun _ => interval_row valid)) ok.2
  | alphabet lo hi first offset =>
    rw [Statement.check,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨start,nonempty,max⟩,lower,_,rfl⟩ := ok
    exact uniform max start (Nat.add_sub_of_le (Nat.le_succ_of_le nonempty))
      (fun _ _ valid => (letters valid lower).iterates)
  | each => exact all (fun _ => all (fun _ sat => invoke_iff.mp (of_decide_eq_true sat))) ok

abbrev Program := List Statement

def check (p : Program) := p.all Statement.check
def Verified (p : Program) := Intrinsics ∧ Visits Statement.Holds p

theorem verified (ok : check p = true) : Verified p := ⟨intrinsics,all statement_ok ok⟩

end JsProof.Test262.BigIntMethod
