import JFlowArithmetic

/-!
A syntax-directed composition rule. Leaves can supply their own
state-changing implementations. The numeric invariant constrains
successful returns only. The first failure still fixes the final world.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.ArithmeticTree
open JsProof.Flow JsProof.Test262 Comma Exponent
variable {sys : Machine} {view : View} {m : Module}
  {x : Val} {u : Unary} {tag : BinaryScript.Unary} {a b : Flow.Expr}
  {p q : BinaryScript.Expr}

inductive Prefix : Unary → BinaryScript.Unary → Prop where
  | plus : Prefix .pos .positive
  | minus : Prefix .neg .negative
  | bits : Prefix .complement .complement

theorem prefix_value (m : Module) (code : Prefix u tag) (sc : Scalar x) :
    ∃ r : Comma.Result, SourceConversion.unaryOp m u x = .done (reply r) ∧
      (∀ h, BinaryScript.unary tag x h = some (r,h)) ∧
      ∀ v, r = .ok v → Scalar v := by
  cases code <;> cases sc with
  | int z =>
    first
    | exact ⟨.error .typeError,rfl,fun _ => rfl,fun _ h => by cases h⟩
    | exact ⟨.ok (big (-z)),rfl,fun _ => rfl,fun _ h => by cases h; exact .int _⟩
    | exact ⟨.ok (big (BinaryScript.Big.complement z)),rfl,fun _ => rfl,
        fun _ h => by cases h; exact .int _⟩
  | real n =>
    first
    | exact ⟨.ok (number n),rfl,fun _ => rfl,fun _ h => by cases h; exact .real _⟩
    | exact ⟨.ok (number n.negate),rfl,fun _ => rfl,fun _ h => by cases h; exact .real _⟩
    | exact ⟨.ok (number (Flow.Numeric.complement n)),rfl,fun _ => rfl,
        fun _ h => by cases h; exact .real _⟩

theorem prefix_step (code : Prefix u tag) (sc : Scalar x) :
    Same sys view (SourceConversion.unaryOp m u x) (BinaryScript.unary tag x) := by
  obtain ⟨out,run,evalStep,_⟩ := prefix_value m code sc
  intro s r h
  rw [run,evalStep]
  constructor
  · rintro ⟨_,ran,rfl⟩
    cases ran
    exact ⟨_,rfl,rfl⟩
  · rintro ⟨_,eq,rfl⟩
    cases eq
    exact ⟨_,.done,rfl⟩

theorem prefix_forward (code : Prefix u tag) (p : BinaryScript.Expr) (h : BinaryScript.World) :
    BinaryScript.evaluate true (.unary tag p) h =
      BinaryScript.forward (BinaryScript.evaluate true p h) (BinaryScript.unary tag) := by
  cases code <;> rfl

theorem unary (code : Prefix u tag) (sub : Matches sys view m a p ∧ Numeric p) :
    Matches sys view m (.unary u a) (.unary tag p) ∧ Numeric (.unary tag p) := by
  constructor
  · have agreement := forward_on_results (k := SourceConversion.unaryOp m u)
      (g := BinaryScript.unary tag) sub.1
      (fun _ ⟨_,_,run⟩ => prefix_step code (sub.2 _ _ _ run))
    intro s r h
    have bind (t : World) : Runs sys (eval m (.unary u a)) s r t ↔
        Runs sys (Act.bind (eval m a) (SourceConversion.unaryOp m u)) s r t := by
      rw [eval,evaluate,Runs.force_bind_iff]
      exact Iff.rfl
    refine (exists_congr (fun t => and_congr (bind t) Iff.rfl)).trans ?_
    rw [prefix_forward code]
    exact agreement s r h
  · intro h v t ok
    rw [prefix_forward code] at ok
    cases eq : BinaryScript.evaluate true p h with
    | none => rw [eq] at ok; cases ok
    | some step =>
      obtain ⟨out,j⟩ := step
      rw [eq] at ok
      cases out with
      | error => cases ok
      | ok w =>
        change BinaryScript.unary tag w j = _ at ok
        obtain ⟨r,_,next,sc⟩ := prefix_value m code (sub.2 _ _ _ eq)
        rw [next] at ok
        exact sc _ (Prod.mk.inj (Option.some.inj ok)).1

theorem sequenced (after : Numeric q) : Numeric (.binary .sequence p q) := by
  intro h v t ok
  rw [BinaryScript.evaluate,BinaryScript.binary] at ok
  cases eq : BinaryScript.evaluate true p h with
  | none => rw [eq] at ok; cases ok
  | some pair =>
    obtain ⟨r,s⟩ := pair
    rw [eq] at ok
    cases r with
    | error => cases ok
    | ok a =>
      change BinaryScript.forward (BinaryScript.evaluate true q s)
        (BinaryScript.applyValues .sequence a) = _ at ok
      cases next : BinaryScript.evaluate true q s with
      | none => rw [next] at ok; cases ok
      | some out =>
        obtain ⟨c,u⟩ := out
        rw [next] at ok
        cases c <;> cases ok
        exact after _ _ _ next

theorem short (isAnd : Bool) (left : Numeric p) (right : Numeric q) :
    Numeric (.binary (if isAnd then .and else .or) p q) := by
  intro h v t ok
  cases isAnd <;> simp only [Bool.false_eq_true,↓reduceIte] at ok
  all_goals rw [BinaryScript.evaluate,BinaryScript.binary] at ok
  all_goals
    cases eq : BinaryScript.evaluate true p h with
    | none => rw [eq] at ok; cases ok
    | some pair =>
      obtain ⟨r,s⟩ := pair
      rw [eq] at ok
      cases r with
      | error => cases ok
      | ok a =>
        rw [BinaryScript.forward] at ok
        split at ok
        · first | exact right _ _ _ ok | cases ok; exact left _ _ _ eq
        · first | exact right _ _ _ ok | cases ok; exact left _ _ _ eq

/-- The first index names numeric inputs. The second names arbitrary
effects whose successful value is discarded before the next expression. -/
inductive Formula (I E : Type) where
  | constant (v : Val) (scalar : Scalar v)
  | arg (i : I)
  | parens (body : Formula I E)
  | before (effect : E) (body : Formula I E)
  | prefixOp {op tag} (pair : Prefix op tag) (body : Formula I E)
  | arithmetic {op code} (pair : SourceConversion.Operator op code)
      (left right : Formula I E)
  | choice (isAnd : Bool) (left right : Formula I E)

variable {I E : Type}

def Formula.moduleExpr (arg : I → Flow.Expr) (effect : E → Flow.Expr) :
    Formula I E → Flow.Expr
  | .constant v _ => .lit v
  | .arg i => arg i
  | .parens a => a.moduleExpr arg effect
  | .before j a => .comma (effect j) (a.moduleExpr arg effect)
  | @Formula.prefixOp _ _ op _ _ a => .unary op (a.moduleExpr arg effect)
  | @Formula.arithmetic _ _ op _ _ a b =>
    .binary op (a.moduleExpr arg effect) (b.moduleExpr arg effect)
  | .choice isAnd a b =>
    .binary (if isAnd then .andOp else .orOp) (a.moduleExpr arg effect) (b.moduleExpr arg effect)

def Formula.profileExpr (arg : I → BinaryScript.Expr) (effect : E → BinaryScript.Expr) :
    Formula I E → BinaryScript.Expr
  | .constant v _ => .literal v
  | .arg i => arg i
  | .parens a => .group (a.profileExpr arg effect)
  | .before j a => .binary .sequence (effect j) (a.profileExpr arg effect)
  | @Formula.prefixOp _ _ _ tag _ a => .unary tag (a.profileExpr arg effect)
  | @Formula.arithmetic _ _ _ code _ a b =>
    .binary (.numeric code) (a.profileExpr arg effect) (b.profileExpr arg effect)
  | .choice isAnd a b =>
    .binary (if isAnd then .and else .or) (a.profileExpr arg effect) (b.profileExpr arg effect)

variable {arg : I → Flow.Expr} {input : I → BinaryScript.Expr}
  {effect : E → Flow.Expr} {action : E → BinaryScript.Expr}

theorem compose (term : Formula I E)
    (inputs : ∀ i, Matches sys view m (arg i) (input i) ∧ Numeric (input i))
    (effects : ∀ j, Matches sys view m (effect j) (action j)) :
    Matches sys view m (term.moduleExpr arg effect) (term.profileExpr input action) ∧
      Numeric (term.profileExpr input action) := by
  induction term with
  | constant v sc => exact ⟨literal _,numeric_literal sc⟩
  | arg i => exact inputs i
  | parens _ ih => exact ⟨grouped ih.1,fun _ _ _ ok => ih.2 _ _ _ ok⟩
  | before j _ ih => exact ⟨comma (effects j) ih.1,sequenced ih.2⟩
  | prefixOp pair _ ih => exact unary pair ih
  | arithmetic pair _ _ l r => exact Arithmetic.compose pair l r
  | choice k _ _ l r => exact ⟨logical k l.1 r.1,short k l.2 r.2⟩

theorem run (term : Formula I E)
    (inputs : ∀ i, Matches sys view m (arg i) (input i) ∧ Numeric (input i))
    (effects : ∀ j, Matches sys view m (effect j) (action j))
    (s : World) (r : Reply) (h : BinaryScript.World) :
    (∃ t, Runs sys (eval m (term.moduleExpr arg effect)) s r t ∧ view t = h) ↔
    ∃ c, VM.Trace BinaryComposition.expansion
      (VM.start (BinaryComposition.expr true (term.profileExpr input action)) (view s))
      (VM.start (.done c) h) ∧ reply c = r :=
  Comma.trace (compose term inputs effects).1 s r h

end JsProof.JSCert.FlowBridge.ArithmeticTree
