import Test262RegExpTextCreate

/-! All receiver methods use the real match array. In the selected
[0] projection, get the full matched text before evaluating the
right-hand operand, which may itself name the String var. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpText
open Objects
open Values (Text)
open StringScripts (World getter)
open RegExpSetSite (Literal)

inductive Query where
  | test (expected : Bool)
  | exec (item : Input)
  | matching (item : Input)
  | search (index : Nat)
  deriving Lean.ToExpr

structure Row where
  source : Literal
  arg : Input
  query : Query
  deriving Lean.ToExpr

structure Program where
  binding : Binding
  body : List Row
  deriving Lean.ToExpr

def inspect (h : World) (i : ObjectId) (e : Input) : Bool :=
  match StringMutation.read h i RegExpExec.zeroKey with
  | some (.primitive d,_) =>
    match value h e with
    | some a => Harness.same d (.text a)
    | none => false
  | _ => false

def Matched (h : World) (i : ObjectId) (e : Input) :=
  ∃ d a, Get getter h i RegExpExec.zeroKey (.object i) 3 (.normal (.primitive d),h) ∧
    Evaluated h e a ∧ Harness.same d (.text a) = true

theorem inspected (ok : inspect h i e = true) : Matched h i e := by
  unfold inspect at ok
  split at ok
  next d t observed =>
    have keep := RegExpExecReuse.preserved observed
    subst t
    split at ok
    next a exp => exact ⟨d,a,StringMutation.read_iff.mp observed,evaluated exp,ok⟩
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpText
