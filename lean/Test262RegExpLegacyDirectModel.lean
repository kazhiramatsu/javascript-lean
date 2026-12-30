import Test262RegExpLegacyDirectAccess

/-! The two forms distinguish iteration over numbered captures from
iteration over literal keys. A setter call needs an input accessor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLegacyDirect
open Objects
open Values (Text Number)
open Objects.RegExpLegacyAccess
open RegExpLegacyRealm
open IntrinsicOwn (Part Fresh Reads)
open RegExpLegacyBag
open Objects.ArrayCallback.Dense (buffer ops request events executes)
open Objects.FunctionDispatch (ListFrom Invoke)

inductive Form where
  | captures
  | pair (a b : Name) (both : Bool)
  deriving DecidableEq, Repr, Lean.ToExpr

structure Expected where
  callable : Bool
  direct : Bool
  instanceError : Bool
  prototypeError : Bool
  values : Bool
  deriving DecidableEq, Repr, Lean.ToExpr

structure Program where
  form : Form
  expected : Expected
  deriving DecidableEq, Repr, Lean.ToExpr

def expected : Expected := ⟨true,true,true,true,true⟩

def enabledCase : Form → Bool
  | .captures => true
  | .pair a b both => available both a && available both b

def check (p : Program) := decide (p.expected = expected) && enabledCase p.form

def Ran (cast : Convert Unit) : Form → Prop
  | .captures => RegExpLegacyKeys.Visits (Each cast false) 1 digits
  | .pair a b both =>
      Dense cast fresh (keys a b) (accepted both) ∧ Each cast both a ∧ Each cast both b

def Verified (p : Program) := p.expected = expected ∧ ∀ cast, Ran cast p.form

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨eq,yes⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true eq,fun cast => ?_⟩
  cases kind : p.form with
  | captures => exact RegExpLegacyKeys.nine fun d => each cast (n := .capture d) rfl
  | pair a b both =>
    rw [kind,enabledCase] at yes
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp yes
    exact ⟨pair cast ha hb,each cast ha,each cast hb⟩

end JsProof.Test262.RegExpLegacyDirect
