import ObjectStringCopies
import ObjectStringBuildPlan

/-! ECMA-262 (2025) §§22.1.3.5 and 22.1.3.16–18. The argument
expressions are evaluated by the caller. The budget limits the size
of a newly constructed value, independently of the language limit.
An oversized allocation never manufactures a JavaScript exception. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Build
open Values (Text Number)

inductive Method where
  | concat
  | times
  | padding (side : Side)
  deriving Repr, Lean.ToExpr, DecidableEq

def Method.name : Method → String
  | .concat => "concat"
  | .times => "repeat"
  | .padding .start => "padStart"
  | .padding .finish => "padEnd"

abbrev Fits (budget n : Nat) := n ≤ min budget ArraySearch.limit

def concat (budget : Nat) (s : Text) : List Value → Recipe
  | [] => .done s
  | x :: xs => .ask (.text x) fun piece =>
    if Fits budget (s.length + piece.length) then concat budget (s ++ piece) xs
    else .unavailable

def counted (budget : Nat) (s : Text) : Offset → Recipe
  | .natural n =>
    if s = [] then .done []
    else if Fits budget (s.length * n) then .done (copies s n)
    else .unavailable
  | _ => .rangeError

def filledWith (budget : Nat) (side : Side) (s : Text) (size : Nat) (f : Text) : Recipe :=
  if f = [] then .done s
  else if Fits budget size then .done (pad side s size f)
  else .unavailable

def padding (budget : Nat) (side : Side) (s : Text) (size : Nat)
    (filler : Option Value) : Recipe :=
  if size ≤ s.length then .done s
  else match filler with
  | none => filledWith budget side s size [0x20]
  | some f => .ask (.text f) (filledWith budget side s size)

def Method.after (m : Method) (budget : Nat) (args : List Value) (s : Text) : Recipe :=
  match m with
  | .concat => Build.concat budget s args
  | .times => .ask (.number (firstArg args)) fun n =>
      counted budget s (ArraySearch.truncate n)
  | .padding side => .ask (.number (firstArg args)) fun n =>
      Build.padding budget side s (ArraySearch.toLength (ArraySearch.truncate n)) (endArg args)

def Method.recipe (m : Method) (budget : Nat) (receiver : Value) (args : List Value) : Recipe :=
  if nullish receiver then .typeError
  else .ask (.text receiver) (m.after budget args)

def Method.run (m : Method) (budget : Nat) (ops : Ops S) (h : Heap S)
    (receiver : Value) (args : List Value) := (m.recipe budget receiver args).run ops h

theorem no_receiver (m : Method) (budget : Nat) (ops : Ops S) (h : Heap S)
    (args : List Value) :
    m.run budget ops h .undef args = some ⟨.typeError,h,[]⟩ ∧
      m.run budget ops h (.primitive .null) args = some ⟨.typeError,h,[]⟩ := ⟨rfl,rfl⟩

theorem no_fill_lookup (budget : Nat) (side : Side) (s : Text) (short : size ≤ s.length)
    (f : Option Value) : padding budget side s size f = .done s := by
  unfold padding
  rw [ite_eq_left short]

theorem empty_filler (budget : Nat) (side : Side) (s : Text) (size : Nat) :
    filledWith budget side s size [] = .done s := rfl

theorem empty_copies (budget n : Nat) : counted budget [] (.natural n) = .done [] := rfl

theorem invalid_count (budget : Nat) (s : Text) (offset : Offset) :
    counted budget s offset = .rangeError ↔ ∀ n, offset ≠ .natural n := by
  cases offset with
  | natural n =>
    have bad : ¬ counted budget s (.natural n) = .rangeError := by
      rw [counted];split
      · intro no;cases no
      · split <;> intro no <;> cases no
    exact ⟨fun no => False.elim (bad no),fun no => False.elim (no n rfl)⟩
  | _ => exact ⟨(fun _ _ eq => by cases eq),fun _ => rfl⟩

theorem run_copies (budget : Nat) (s : Text) (n : Nat) (ok : Fits budget (s.length * n)) :
    counted budget s (.natural n) = .done (copies s n) := by
  rw [counted]
  split
  next empty => rw [empty,copies_empty]
  next => rfl

theorem oversized (budget n : Nat) (s : Text) (big : ¬ Fits budget (s.length * n)) :
    counted budget s (.natural n) = .unavailable := by
  have present : s ≠ [] := by
    intro empty
    rw [empty,List.length_nil,Nat.zero_mul] at big
    exact big (Nat.zero_le _)
  rw [counted,ite_eq_right present,ite_eq_right big]

theorem padded (side : Side) (s f : Text) (small : Fits budget size) :
    filledWith budget side s size f = .done (pad side s size f) := by
  rw [filledWith]
  split
  next empty => rw [pad,ite_eq_left (Or.inr empty)]
  next => rfl

end JsProof.Objects.Strings.Build
