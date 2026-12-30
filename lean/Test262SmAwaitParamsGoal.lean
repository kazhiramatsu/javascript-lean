import Test262SmEvalSyntaxCaught

/-!
ECMA-262 (2025) §§15.2–15.9. Arrow parameters inherit Await, async arrows force it, ordinary function parameters reset it. A nested function body has its own grammar goal. AwaitExpression is forbidden directly inside the admitted parameter lists. These predicates only classify the marked use after the whole supported skeleton has been checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAwaitParams
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

inductive Flavor where
  | ordinary | asynchronous | asyncGen | arrow | asyncArrow
  deriving Repr, DecidableEq, Lean.ToExpr

def Flavor.asyncBody : Flavor → Bool
  | .ordinary | .arrow => false
  | _ => true

def Flavor.parameter (outer : Bool) : Flavor → Bool
  | .arrow => outer
  | f => f.asyncBody

inductive Use where
  | bare | rest | ratio | awaitOne
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Goal where
  | leaf (use : Use)
  | formal (kind : Flavor) (inner : Goal)
  | body (kind : Flavor) (inner : Goal)
  deriving Repr, DecidableEq, Lean.ToExpr

/-- The sole use in the closed template lies under any finite stack of
function boundaries. Formal parameter and body context are independent. -/
def Goal.allowed (outer formal : Bool) : Goal → Bool
  | .leaf .bare | .leaf .rest => !outer
  | .leaf .ratio => !(outer && formal)
  | .leaf .awaitOne => outer && !formal
  | .formal kind g => g.allowed (kind.parameter outer) true
  | .body kind g => g.allowed kind.asyncBody false

inductive Legal : Bool → Bool → Goal → Prop where
  | identifier : Legal false p (.leaf .bare)
  | binding : Legal false p (.leaf .rest)
  | divide : Legal false p (.leaf .ratio)
  | waitRegex : Legal true false (.leaf .ratio)
  | operand : Legal true false (.leaf .awaitOne)
  | ordinary : Legal false true e → Legal a p (.formal .ordinary e)
  | asynchronous : Legal true true e → Legal a p (.formal .asynchronous e)
  | generator : Legal true true e → Legal a p (.formal .asyncGen e)
  | inheritGoal : Legal a true e → Legal a p (.formal .arrow e)
  | forced : Legal true true e → Legal a p (.formal .asyncArrow e)
  | block : Legal kind.asyncBody false e → Legal a p (.body kind e)

theorem Legal.computes (ok : Legal a p g) : g.allowed a p = true := by
  induction ok with
  | identifier | binding | divide | waitRegex | operand => rfl
  | _ _ ih => exact ih

theorem allowed_iff {g : Goal} : g.allowed a p = true ↔ Legal a p g := by
  refine ⟨?_,Legal.computes⟩
  induction g generalizing a p with
  | leaf u =>
    cases u <;> cases a <;> cases p <;> intro yes <;>
      first | exact .identifier | exact .binding | exact .divide | exact .waitRegex |
        exact .operand | cases yes
  | formal k e ih =>
    cases k <;> intro yes
    · exact .ordinary (ih yes)
    · exact .asynchronous (ih yes)
    · exact .generator (ih yes)
    · exact .inheritGoal (ih yes)
    · exact .forced (ih yes)
  | body k e ih => intro yes;exact .block (ih yes)

theorem resets (a p e) : Legal a p (.formal .ordinary e) ↔ Legal false true e :=
  ⟨fun h => by cases h; assumption, Legal.ordinary⟩

theorem inherits (a p e) : Legal a p (.formal .arrow e) ↔ Legal a true e :=
  ⟨fun h => by cases h; assumption, Legal.inheritGoal⟩

theorem body_boundary (a p outer k) :
    Legal a p (.formal outer (.body k (.leaf .awaitOne))) ↔ k.asyncBody = true := by
  rw [← allowed_iff]
  simp only [Goal.allowed,Bool.not_false,Bool.and_true]

theorem no_regexp (p) : ¬Legal true p (.formal .arrow (.leaf .ratio)) :=
  fun ok => Bool.false_ne_true ok.computes

theorem ordinary_division (p) : Legal false p (.formal .arrow (.leaf .ratio)) :=
  .inheritGoal .divide

inductive Form where
  | declaration | binding | expression
  deriving Repr, DecidableEq, Lean.ToExpr

structure Code where
  form : Form
  goal : Goal
  deriving Repr, DecidableEq, Lean.ToExpr

def Code.valid (c : Code) := c.goal.allowed false false

theorem valid_iff {c : Code} : c.valid = true ↔ Legal false false c.goal := allowed_iff
theorem invalid_iff {c : Code} : c.valid = false ↔ ¬ Legal false false c.goal := by
  rw [← valid_iff,Bool.eq_false_iff]

end JsProof.Test262.SmAwaitParams
