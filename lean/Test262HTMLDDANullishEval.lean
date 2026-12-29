import Test262HTMLDDANullishGrammar

/-! These direct eval strings have no names, calls, property references,
bindings, strings, BigInts or Symbols. Every leaf is a Number. The host
only observes syntax failure or normal completion. Quantify over all
total numeric and comparison results on the Number/Boolean domain, so
no approximation of an unobserved exponentiation result is required. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDANullish
open Values (Number Text)
open Objects

inductive Scalar where
  | number (x : Number)
  | flag (b : Bool)

def Scalar.truth : Scalar → Bool
  | .number x => x.truth
  | .flag b => b

def Scalar.datum : Scalar → Values.Datum
  | .number x => .number x
  | .flag b => .flag b

theorem never_nullish (x : Scalar) : x.datum.nullish = false := by cases x <;> rfl

structure Numeric where
  arithmetic : Compound.Binary → Scalar → Scalar → Number
  relation : Relational.Op → Scalar → Scalar → Bool
  equal : Bool → Bool → Scalar → Scalar → Bool

def applyLink (ops : Numeric) (op : Link) (x : Scalar) (y : Unit → Scalar) : Scalar :=
  match op with
  | .coalesce => x
  | .conjunction => if x.truth then y () else x
  | .disjunction => if x.truth then x else y ()
  | .arithmetic b => .number (ops.arithmetic b x (y ()))
  | .relation r => .flag (ops.relation r x (y ()))
  | .equal s i => .flag (ops.equal s i x (y ()))

def execute (ops : Numeric) : Tree → Scalar
  | .literal n => .number (.ofNat n)
  | .group e => execute ops e
  | .op op x y => applyLink ops op (execute ops x) (fun _ => execute ops y)

inductive Evaluates (ops : Numeric) : Tree → Scalar → Prop where
  | number : Evaluates ops (.literal n) (.number (.ofNat n))
  | group : Evaluates ops e x → Evaluates ops (.group e) x
  | defined : Evaluates ops l x → x.datum.nullish = false → Evaluates ops (.op .coalesce l r) x
  | leftAnd : Evaluates ops l x → x.truth = false → Evaluates ops (.op .conjunction l r) x
  | rightAnd : Evaluates ops l x → x.truth = true → Evaluates ops r y →
      Evaluates ops (.op .conjunction l r) y
  | leftOr : Evaluates ops l x → x.truth = true → Evaluates ops (.op .disjunction l r) x
  | rightOr : Evaluates ops l x → x.truth = false → Evaluates ops r y →
      Evaluates ops (.op .disjunction l r) y
  | arithmetic : Evaluates ops l x → Evaluates ops r y →
      Evaluates ops (.op (.arithmetic b) l r) (.number (ops.arithmetic b x y))
  | relation : Evaluates ops l x → Evaluates ops r y →
      Evaluates ops (.op (.relation b) l r) (.flag (ops.relation b x y))
  | equal : Evaluates ops l x → Evaluates ops r y →
      Evaluates ops (.op (.equal s i) l r) (.flag (ops.equal s i x y))

theorem total (ops : Numeric) (e : Tree) : Evaluates ops e (execute ops e) := by
  induction e with
  | literal => exact .number
  | group _ ih => exact .group ih
  | op op l r a b =>
    cases op with
    | coalesce => exact .defined a (never_nullish _)
    | conjunction =>
      rw [execute,applyLink]
      cases yes : (execute ops l).truth with
      | false => exact .leftAnd a yes
      | true => exact .rightAnd a yes b
    | disjunction =>
      rw [execute,applyLink]
      cases yes : (execute ops l).truth with
      | false => exact .rightOr a yes b
      | true => exact .leftOr a yes
    | arithmetic => exact .arithmetic a b
    | relation => exact .relation a b
    | equal => exact .equal a b

structure EvalCall where
  code : Text
  expectsSyntaxError : Bool
  deriving Repr, Lean.ToExpr

def runCall (call : EvalCall) : Bool :=
  match readCode call.code with
  | some tree => decide (conflict tree = call.expectsSyntaxError)
  | none => false

def EvalResult (call : EvalCall) :=
  ∃ tree, readCode call.code = some tree ∧
    ((call.expectsSyntaxError = true ∧ Conflict tree) ∨
     (call.expectsSyntaxError = false ∧ ¬ Conflict tree ∧
       ∀ ops, ∃ value, Evaluates ops tree value))

theorem eval_iff (call : EvalCall) : runCall call = true ↔ EvalResult call := by
  constructor
  · intro ok
    unfold runCall at ok
    cases hit : readCode call.code with
    | none => rw [hit] at ok; cases ok
    | some tree =>
      rw [hit] at ok
      have eq : conflict tree = call.expectsSyntaxError := of_decide_eq_true ok
      refine ⟨tree,hit,?_⟩
      cases found : call.expectsSyntaxError with
      | true => exact .inl ⟨rfl,(conflict_iff tree).mp (eq.trans found)⟩
      | false =>
        refine .inr ⟨rfl,?_,fun ops => ⟨_,total ops tree⟩⟩
        intro bad
        have impossible := (eq.trans found).symm.trans ((conflict_iff tree).mpr bad)
        cases impossible
  · rintro ⟨tree,hit,outcome⟩
    rw [runCall,hit]
    apply decide_eq_true
    rcases outcome with ⟨yes,clash⟩ | ⟨no,safe,_⟩
    · exact ((conflict_iff tree).mpr clash).trans yes.symm
    · rw [no]
      cases yes : conflict tree with
      | false => rfl
      | true => exact False.elim (safe ((conflict_iff tree).mp yes))

end JsProof.Test262.HTMLDDANullish
