import Test262CallTail

/-!
ECMA-262 (2025) §§13.13–15 and 15.10. A syntactic position alone is insufficient. Short circuiting and conditions must actually reach the operand. A call with a pending continuation cannot release the frame.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TailPosition
open GeneratorMeta (V key num ascii)
open Objects (Object)
open TemplateTail (Stack Label Within limit)
open CallTail (Context Transfer)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish)

inductive Atom where
  | null | undef | zero | flag (b : Bool)
  deriving Lean.ToExpr, Repr

def Atom.value : Atom → V
  | .null => .primitive .null
  | .undef => .undef
  | .zero => num 0
  | .flag b => .primitive (.flag b)

def Atom.truth : Atom → Bool
  | .flag b => b
  | _ => false

def Atom.nullish : Atom → Bool
  | .null | .undef => true
  | _ => false

inductive Op where
  | and | or | coalesce | comma
  deriving Lean.ToExpr, Repr

def Op.next (v : Atom) : Op → Bool
  | .and => v.truth
  | .or => !v.truth
  | .coalesce => v.nullish
  | .comma => true

inductive Term where
  | call
  | atom (v : Atom)
  | group (e : Term)
  | binary (op : Op) (left right : Term)
  | conditional (test yes no : Term)
  deriving Lean.ToExpr, Repr

/-- Syntactic candidate sites within the return operand. -/
def Term.tail : Term → Bool
  | .call => true
  | .atom _ => false
  | .group e => e.tail
  | .binary _ _ right => right.tail
  | .conditional _ yes no => yes.tail || no.tail

/-- Only a call with no remaining operand computation can transfer directly. -/
inductive Found where
  | transfer
  | pending
  | value (v : Atom)

def Term.eval : Term → Found
  | .call => .transfer
  | .atom v => .value v
  | .group e => e.eval
  | .binary op left right =>
    match left.eval with
    | .value v => if op.next v then right.eval else .value v
    | _ => .pending
  | .conditional test yes no =>
    match test.eval with
    | .value v => if v.truth then yes.eval else no.eval
    | _ => .pending

inductive Selected : Term → Prop where
  | direct : Selected .call
  | group : Selected e → Selected (.group e)
  | right {left : Term} {op : Op} : left.eval = .value v → op.next v = true → Selected right →
      Selected (.binary op left right)
  | yes {test : Term} : test.eval = .value v → v.truth = true → Selected yes →
      Selected (.conditional test yes no)
  | no {test : Term} : test.eval = .value v → v.truth = false → Selected no →
      Selected (.conditional test yes no)

theorem Selected.tail (ok : Selected e) : e.tail = true := by
  induction ok with
  | direct => rfl
  | group _ ih | right _ _ _ ih => exact ih
  | yes _ _ _ ih => rw [Term.tail,ih]; rfl
  | no _ _ _ ih => rw [Term.tail,ih,Bool.or_true]

theorem Selected.eval (ok : Selected e) : e.eval = .transfer := by
  induction ok with
  | direct => rfl
  | group _ ih => exact ih
  | right seen guard _ ih | yes seen guard _ ih | no seen guard _ ih =>
    rw [Term.eval,seen]
    dsimp only
    rw [guard]
    exact ih

theorem selected_iff {e : Term} : e.eval = .transfer ↔ Selected e := by
  refine ⟨?_,Selected.eval⟩
  induction e with
  | call => exact fun _ => .direct
  | atom _ => intro bad; cases bad
  | group _ ih => exact fun ok => .group (ih ok)
  | binary op l r _ ih =>
    rw [Term.eval]
    cases seen : l.eval with
    | transfer | pending => intro bad; cases bad
    | value v =>
      dsimp only
      cases cond : op.next v with
      | false => intro bad; cases bad
      | true => exact fun ok => .right seen cond (ih ok)
  | conditional t a b _ yes no =>
    rw [Term.eval]
    cases seen : t.eval with
    | transfer | pending => intro bad; cases bad
    | value v =>
      dsimp only
      cases cond : v.truth with
      | true => exact fun ok => .yes seen cond (yes ok)
      | false => exact fun ok => .no seen cond (no ok)

theorem left_pending (op : Op) (right : Term) :
    ¬ Selected (.binary op .call right) := by
  intro selected
  cases selected.eval

end JsProof.Test262.TailPosition
