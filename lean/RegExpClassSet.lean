import TextValue

/-!
A fragment of CompileToCharSet for v-mode character classes. Set operations
are on whole strings of code points. In particular, removing a single
digit does not remove the keycap string starting with that digit.
The operands here have no empty string, captures, or case folding.
-/
set_option backward.match.sparseCases false
namespace JsProof.RegExp.Sets

inductive Operand where
  | underscore | range | digit | hexDigit | keycap | alternatives
  deriving Repr, Lean.ToExpr

inductive Op where
  | union | intersection | difference
  deriving Repr, Lean.ToExpr

structure Pattern where
  left : Operand
  op : Op
  right : Operand
  deriving Repr, Lean.ToExpr

/-- The only non-singleton strings in this grammar are the sequences
    from Emoji_Keycap_Sequence, including the selector and enclosing mark. -/
inductive Word where
  | one (n : Nat)
  | cap (n : Nat)
  deriving Repr

def Word.points : Word → List Nat
  | .one n => [n]
  | .cap n => [n,0xFE0F,0x20E3]

def decimal (n : Nat) := 0x30 ≤ n && n ≤ 0x39

def Operand.includes : Operand → Word → Bool
  | .underscore,.one n => n == 0x5F
  | .range,.one n => 0x30 ≤ n && n ≤ 0x39
  | .digit,.one n => decimal n
  | .hexDigit,.one n =>
    decimal n || (0x41 ≤ n && n ≤ 0x46) || (0x61 ≤ n && n ≤ 0x66)
  | .keycap,.cap n => n == 0x23 || n == 0x2A || decimal n
  | .alternatives,.one n => n == 0x30 || n == 0x32 || n == 0x34
  | .alternatives,.cap n => n == 0x39
  | _,_ => false

def Pattern.Member (p : Pattern) (w : Word) : Prop :=
  let left := p.left.includes w = true
  let right := p.right.includes w = true
  match p.op with
  | .union => left ∨ right
  | .intersection => left ∧ right
  | .difference => left ∧ ¬right

def Pattern.has (p : Pattern) (w : Word) : Bool :=
  let l := p.left.includes w
  let r := p.right.includes w
  match p.op with
  | .union => l || r
  | .intersection => l && r
  | .difference => l && !r

theorem Pattern.membership (p : Pattern) (w : Word) : p.has w = true ↔ p.Member w := by
  unfold has Member
  cases p.op <;> cases p.left.includes w <;> cases p.right.includes w <;> decide

theorem Pattern.difference (a b : Operand) (w : Word) :
    (Pattern.mk a .difference b).has w = true ↔
      a.includes w = true ∧ b.includes w = false := by
  change ((a.includes w && !b.includes w) = true) ↔ _
  cases a.includes w <;> cases b.includes w <;> decide

theorem range_digit (w : Word) :
    Operand.range.includes w = Operand.digit.includes w := by
  cases w <;> rfl

theorem keycap (n : Nat) :
    Operand.keycap.includes (.cap n) = true ↔
      n = 0x23 ∨ n = 0x2A ∨ (0x30 ≤ n ∧ n ≤ 0x39) := by
  change ((Nat.beq n 0x23 || Nat.beq n 0x2A || (decide (0x30 ≤ n) && decide (n ≤ 0x39))) = true) ↔ _
  rw [Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq,
    decide_eq_true_eq,decide_eq_true_eq,or_assoc]

end JsProof.RegExp.Sets
