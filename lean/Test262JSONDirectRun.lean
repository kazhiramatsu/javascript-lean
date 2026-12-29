import Test262JSONDirectCall

/-! Process every statement. A symbol binding is visible only after
its declaration. Accepted Scripts finish with an observed invocation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONDirect
open Values

inductive Expected where
  | same (literal : Literal)
  | syntaxError | typeError | completes
  deriving Repr, Lean.ToExpr

inductive Statement where
  | create (name : String)
  | observe (arg : Operand) (result : Expected)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def matchesResult : Expected → JSONGrammar.Result → Bool
  | .syntaxError,.syntaxError | .typeError,.typeError | .completes,.normal .. => true
  | .same x,.normal (.primitive v) _ => decide (x.eval = some v)
  | _,_ => false

inductive Observed : Expected → JSONGrammar.Result → Prop where
  | invalid : Observed .syntaxError .syntaxError
  | badType : Observed .typeError .typeError
  | finishes : Observed .completes (.normal v h)
  | primitive (same : x.eval = some v) : Observed (.same x) (.normal (.primitive v) h)

theorem observed {want result} (ok : matchesResult want result = true) :
    Observed want result := by
  cases want with
  | syntaxError => cases result <;> cases ok; exact .invalid
  | typeError => cases result <;> cases ok; exact .badType
  | completes => cases result <;> cases ok; exact .finishes
  | same x =>
    cases result with
    | syntaxError | typeError => cases ok
    | normal value h =>
      cases value with
      | primitive v => exact .primitive (of_decide_eq_true ok)
      | object | symbol => cases ok

def accepts (b : Binding) (a : Operand) (e : Expected) :=
  (invoke b a).any (matchesResult e)

def Observation (b : Binding) (a : Operand) (e : Expected) :=
  ∃ out, Called b a out ∧ Observed e out

theorem accepted {b a e} (ok : accepts b a e = true) : Observation b a e := by
  unfold accepts at ok
  cases result : invoke b a with
  | none => rw [result] at ok; cases ok
  | some out =>
    rw [result] at ok
    exact ⟨out,called result,observed ok⟩

def run (b : Binding) : Program → Bool
  | [] => false
  | .create name::rest => b.isNone && run (some name) rest
  | .observe a e::rest => accepts b a e && (rest.isEmpty || run b rest)

inductive Steps : Binding → Program → Prop where
  | bind (rest : Steps (some name) tail) : Steps none (.create name::tail)
  | last (call : Observation b a e) : Steps b [.observe a e]
  | more (call : Observation b a e) (rest : Steps b tail) : Steps b (.observe a e::tail)

theorem ran {program b} (ok : run b program = true) : Steps b program := by
  induction program generalizing b with
  | nil => cases ok
  | cons s tail ih =>
    cases s with
    | create name =>
      rw [run] at ok
      cases b with
      | none => exact .bind (ih (Bool.and_eq_true_iff.mp ok).2)
      | some => cases ok
    | observe a e =>
      rw [run] at ok
      obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
      cases tail with
      | nil => exact .last (accepted one)
      | cons => exact .more (accepted one) (ih rest)

def check (p : Program) := run none p

def Verified (p : Program) := Steps none p

theorem verified {p} (ok : check p = true) : Verified p := ran ok

end JsProof.Test262.JSONDirect
