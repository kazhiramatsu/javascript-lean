import Test262RegExpPatternReplaceCells

/-! A failed comparison retains the actual returned text. Unsupported
method calls remain distinct from observable comparison failures. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPatternReplace
open Objects
open Values (Text)
open StringScripts (World)
open RegExpTemplate (initial)

structure Program where
  names : Bindings
  query : Query
  expected : Text
  deriving Lean.ToExpr

def run (c : Program) : Option (Text × World) :=
  if fresh c.names then invoke c.query initial else none

def Executed (c : Program) (s : Text) (t : World) :=
  Invoked c.query initial s t ∧ Observed s c.expected c.names

theorem executed (ok : run c = some (s,t)) : Executed c s t := by
  rw [run] at ok
  split at ok
  next valid => exact ⟨invoked ok,observed valid _ _⟩
  next => cases ok

def check (p : Program) : Bool :=
  match run p with
  | some (s,_) => decide (s = p.expected)
  | none => false

def Verified (p : Program) := ∃ t, Executed p p.expected t

theorem verified (ok : check c = true) : Verified c := by
  unfold check at ok
  split at ok
  next s t hit =>
    have same := of_decide_eq_true ok
    subst s
    exact ⟨t,executed hit⟩
  next => cases ok

theorem mismatch (ok : run c = some (s,t)) (different : s ≠ c.expected) :
    Executed c s t ∧ check c = false := by
  refine ⟨executed ok,?_⟩
  rw [check,ok]
  exact decide_eq_false different

end JsProof.Test262.RegExpPatternReplace
