import Test262IntlSignProgram
import Test262IntlSignNumber

/-!
Verify the whole Cartesian product, retaining exact construction and
call counts. The source reader fixes operand and display order and compares
one expected value for every call. Negative-zero conversion occurs before
rounding while the number-format pattern is selected afterwards.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSign
open Values Objects


open Intl.Sign

structure Selection (s : Style) (m : Display) (x : Operand) : Prop where
  value : Argument x
  fixed : ∀ b n, x = .finite b n → DigitsReady s (n.decimal b)
  negative : let c := category s x
    pick m c = .negative ↔ c.minus = true ∧
      (m = .auto ∨ m = .always ∨ ((m = .negative ∨ m = .exceptZero) ∧ c.zero = false))
  positive : let c := category s x
    pick m c = .positive ↔ c.minus = false ∧
      (m = .always ∨ (m = .exceptZero ∧ c.zero = false))

theorem selected (s m x) : Selection s m x :=
  ⟨argument _,fun b n _ => ready s b n,chosenNegative ..,chosenPositive ..⟩

abbrev Method (α : Type) := Data → Style → Display → Operand → α

def row {α : Type} (present : Method α) (d : Data) (f : Form) (m : Display) :=
  f.arguments.map (present d f.style m)

def outputs {α : Type} (present : Method α) (d : Data) (f : Form) :=
  f.modes.map (row present d f)

inductive Checks {α : Type} (observe : Display → Operand → α → Prop) (s : Style)
    (m : Display) : List Operand → List α → Prop where
  | done : Checks observe s m [] []
  | next : Selection s m a → observe m a v →
      Checks observe s m xs vs → Checks observe s m (a::xs) (v::vs)

inductive Rows {α : Type} (observe : Display → Operand → α → Prop) (f : Form) :
    List Display → List (List α) → Prop where
  | done : Rows observe f [] []
  | next : Initialized f.style m → Checks observe f.style m f.arguments answers →
      Rows observe f ms rest → Rows observe f (m::ms) (answers::rest)

variable {α : Type} {d : Data} {f : Form} {present : Method α}
  {observe : Display → Operand → α → Prop}

theorem checked (observed : ∀ m x, observe m x (present d f.style m x)) (m : Display)
    (xs : List Operand) : Checks observe f.style m xs (xs.map (present d f.style m)) := by
  induction xs with
  | nil => exact .done
  | cons _ _ ih => exact .next (selected ..) (observed ..) ih

theorem complete (observed : ∀ m x, observe m x (present d f.style m x)) :
    Rows observe f f.modes (outputs present d f) := by
  unfold outputs
  induction f.modes with
  | nil => exact .done
  | cons m _ ih => exact .next (initialized ..) (checked observed m _) ih

theorem Checks.length {s m xs vs} (ok : Checks observe s m xs vs) : vs.length = xs.length := by
  induction ok with
  | done => rfl
  | next _ _ _ ih => exact congrArg Nat.succ ih

theorem Rows.length {ms vs} (ok : Rows observe f ms vs) :
    vs.length = ms.length ∧ (vs.flatten).length = ms.length * f.arguments.length := by
  induction ok with
  | done => exact ⟨rfl,(Nat.zero_mul _).symm⟩
  | next _ calls _ ih =>
    refine ⟨congrArg Nat.succ ih.1,?_⟩
    rw [List.flatten_cons,List.length_append,ih.2,calls.length,List.length_cons,Nat.succ_mul,Nat.add_comm]

end JsProof.Test262.IntlSign
