import JFlowActionStore

/-!
The left operand precedes the right one, including both journals.
An operator is admitted only with a proof of its primitive semantics.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Effects
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula
open Frames Integers Bindings

variable {A B C D : Type} {m : Module} {s t : World} {keys : List String}
  {rights : Rights} {f : InputsByName} {cs : Contracts} {key : String}
  {a b c e : Flow.Expr} {p : Action B} {q : Action D}
  {emit : A → B} {send : C → D} {xs : Journal.Log} {op : Binary}

variable {u : Unary} {tag : BinaryScript.Unary} {code : Code}

def unary (pair : Prefix u tag) (arg : Numeric m keys rights a) :
    Numeric m keys rights (.unary u a) := by
  apply (arg.thenValue (SourceConversion.unaryOp m u) (signed tag) ?_).change
  · intro cs s f out t frame
    rw [eval,evaluate,Runs.force_bind_iff]
    rfl
  intro sys s f x hit
  cases pair <;> exact .done

def combine {emit : A → Val} (left : Numeric m keys rights a)
    (right : ∀ x : Int, Checked m keys rights emit (Flow.combine m op (big x) (eval m b))) :
    Checked m keys rights emit (eval m (.binary op a b)) := by
  apply (left.bind (fun v => Flow.combine m op v (eval m b)) right).change
  intro cs s f out t frame
  rw [eval,evaluate,Runs.force_bind_iff]
  rfl

def arithmetic (pair : SourceConversion.Operator op code)
    (left : Numeric m keys rights a) (right : Numeric m keys rights b)
    (safe : ∀ f y, (right.compute f).result = .ok y → fits code y = true) :
    Numeric m keys rights (.binary op a b) := by
  apply combine left
  intro x
  rw [Flow.combine,pair.eager]
  apply right.thenValue (SourceConversion.binaryOp m op (big x))
    (fun y => Integers.calculate x y code)
  intro sys s f y hit
  refine (Arithmetic.source pair (.int x) (.int y)).mpr ⟨?_,rfl⟩
  rw [← Arithmetic.integer pair, Integers.run (safe f y hit)]
  cases Integers.calculate x y code <;> rfl

def comparison {rel : Int → Int → Bool} (kind : Condition.Comparison op rel)
    (left : Numeric m keys rights a) (right : Numeric m keys rights b) :
    Predicate m keys rights (.binary op a b) := by
  apply combine left
  intro x
  rw [Flow.combine,kind.eager]
  apply right.thenValue (SourceConversion.binaryOp m op (big x))
    (fun y => .ok (flag (rel x y)))
  intro sys s f y hit
  rw [SourceConversion.binaryOp,kind.value]
  exact .done

def negate (arg : Predicate m keys rights a) : Predicate m keys rights (.unary .not a) := by
  apply (arg.thenValue (SourceConversion.unaryOp m .not) (fun v => .ok (flag (!Flow.truth v))) ?_).change
  · intro cs s f out t frame
    rw [eval,evaluate,Runs.force_bind_iff]
    rfl
  intro sys s f v hit
  exact .done

theorem interrupted {err : BinaryScript.Fault} (left : Numeric m keys rights a)
    (scope : Scope m s keys f rights) (ok : left.needs cs s.heap f)
    (failure : (left.compute f).result = .error err) (op : Binary) (b : Flow.Expr) :
    Runs (guarded m cs) (eval m (.binary op a b)) s (.error (Comma.fault err))
      (Journal.run s (left.compute f).log) := by
  have ran := left.runs ok scope
  rw [Record.exit,failure] at ran
  rw [eval,evaluate,Runs.force_bind_iff]
  exact Application.stop ran

end JsProof.JSCert.FlowBridge.Effects
