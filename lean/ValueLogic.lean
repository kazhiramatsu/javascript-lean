import Syntax

/- A value carries the observations available to control flow. The payload
   can be the actual JS value or a symbolic variable. The two observations
   are distinct, in particular for the empty string, zero and false. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

inductive Property where
  | length
  | index (i : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Output (V : Type) where
  | ret (value : V) (truth : Bool) (nullish : Bool)
  | typeError
  | prototype (key : Property)
  deriving Repr, DecidableEq

-- A prototype lookup would leave the pure fragment. This is a boundary,
-- never a JavaScript exception or a successful read of undefined.
def Output.isolated : Output V → Bool
  | .prototype _ => false
  | _ => true

def Output.map (f : V → W) : Output V → Output W
  | .ret x t n => .ret (f x) t n
  | .typeError => .typeError
  | .prototype i => .prototype i

def Output.test : Output V → Option Bool
  | .ret _ t _ => some t
  | _ => none

def Output.invert (inject : Bool → V) : Output V → Output V
  | .ret _ t _ => .ret (inject (!t)) (!t) false
  | other => other

inductive Logical where
  | andOp | orOp | coalesce
  deriving Repr, DecidableEq, Lean.ToExpr

def Logical.takesRight : Logical → Output V → Bool
  | .andOp, .ret _ t _ => t
  | .orOp, .ret _ t _ => !t
  | .coalesce, .ret _ _ n => n
  | _, _ => false

inductive Tree (A : Type) where
  | leaf (value : A)
  | neg (e : Tree A)
  | bin (op : Logical) (left right : Tree A)
  | cond (test yes no : Tree A)
  deriving Repr, Lean.ToExpr

structure Interpreter (A V : Type) where
  read : A → Output V
  boolean : Bool → V

variable {A V W : Type}

def Interpreter.eval (sem : Interpreter A V) : Tree A → Output V
  | .leaf a => sem.read a
  | .neg e => (sem.eval e).invert sem.boolean
  | .bin op a b =>
    let v := sem.eval a
    if op.takesRight v then sem.eval b else v
  | .cond c a b =>
    let v := sem.eval c
    match v.test with
    | none => v
    | some true => sem.eval a
    | some false => sem.eval b

theorem Output.map_test (f : V → W) (v : Output V) :
    (v.map f).test = v.test := by cases v <;> rfl

theorem Output.map_isolated (f : V → W) (v : Output V) :
    (v.map f).isolated = v.isolated := by cases v <;> rfl

theorem Output.map_invert (f : V → W) (v : Output V) (b : Bool → V) :
    (v.map f).invert (f ∘ b) = (v.invert b).map f := by cases v <;> rfl

theorem Logical.map_takesRight (f : V → W) (op : Logical) (v : Output V) :
    op.takesRight (v.map f) = op.takesRight v := by cases op <;> cases v <;> rfl

def Tree.all (p : A → Bool) : Tree A → Bool
  | .leaf a => p a
  | .neg e => e.all p
  | .bin _ a b => a.all p && b.all p
  | .cond c a b => c.all p && a.all p && b.all p

-- Replacing symbolic payloads after evaluation gives the same result as
-- reading their values before evaluation. The directions of all branches
-- are preserved, including abrupt and observable property lookups.
theorem Interpreter.map_eval {s : Interpreter A V} {t : Interpreter A W} (f : V → W)
    {p : A → Bool} (reads : ∀ a, p a = true → t.read a = (s.read a).map f)
    (booleans : t.boolean = f ∘ s.boolean) {e : Tree A} (ok : e.all p = true) :
    t.eval e = (s.eval e).map f := by
  induction e with
  | leaf a => exact reads a ok
  | neg e ih => rw [eval, eval, ih ok, booleans, Output.map_invert]
  | bin op a b left right =>
    rw [Tree.all, Bool.and_eq_true] at ok
    rw [eval, eval, left ok.1, right ok.2]
    dsimp only
    rw [Logical.map_takesRight]
    cases op.takesRight (s.eval a) <;> rfl
  | cond c a b test yes no =>
    rw [Tree.all, Bool.and_eq_true, Bool.and_eq_true] at ok
    rw [eval, eval, test ok.1.1, yes ok.1.2, no ok.2]
    dsimp only
    rw [Output.map_test]
    cases (s.eval c).test with
    | none => rfl
    | some t => cases t <;> rfl

theorem Interpreter.coalesce_present (s : Interpreter A V) {a : Tree A}
    (h : s.eval a = .ret v t false) (b : Tree A) :
    s.eval (.bin .coalesce a b) = .ret v t false := by
  rw [eval, h]
  rfl

theorem Interpreter.coalesce_absent (s : Interpreter A V) {a : Tree A}
    (h : s.eval a = .ret v t true) (b : Tree A) :
    s.eval (.bin .coalesce a b) = s.eval b := by
  rw [eval, h]
  rfl

end JsProof.Values
