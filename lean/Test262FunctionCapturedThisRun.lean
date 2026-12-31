import Test262FunctionCapturedThisRead

/-! Both observations of a declarative call and the final object environment call must succeed in order. Any additional captured tail suffices. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionCapturedThis
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open Objects.Compound.Env (Record Context Resolves resolve read)
open AsyncActivation (Receiver bindThis)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionEvalWithParam (base globalId entry literal receiver)

def Case.site (c : Case) := Site.parameter c.useF

def agrees (strict : Bool) (s : Site) (expected : V) :=
  decide (invoke strict s (tails true) = some expected)

def check (p : Program) :=
  agrees p.strict p.flat.site p.flat.expected &&
    agrees p.strict p.upvar.site p.upvar.expected &&
    agrees p.strict .property p.expected

def Verified (p : Program) :=
  ∀ outer, Called p.strict p.flat.site outer p.flat.escape p.flat.expected ∧
    Called p.strict p.upvar.site outer p.upvar.escape p.upvar.expected ∧
    Called p.strict .property outer false p.expected

theorem agree {strict s v} {outer mode} :
    agrees strict s v = true ↔ Called strict s outer mode v := by
  rw [agrees,invoked]
  constructor
  · intro ok
    have eq := Option.some.inj (of_decide_eq_true ok)
    rw [← eq]
    exact called ..
  · intro run
    exact decide_eq_true (congrArg some (forced run).symm)

theorem verified {p} (h : check p = true) : Verified p := by
  intro outer
  have ⟨both,c⟩ := Bool.and_eq_true_iff.mp h
  have ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
  exact ⟨agree.mp a,agree.mp b,agree.mp c⟩

theorem exact {p} : check p = true ↔ Verified p := by
  refine ⟨verified,fun run => ?_⟩
  have ⟨a,b,c⟩ := run []
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨agree.mpr a,agree.mpr b⟩,agree.mpr c⟩

end JsProof.Test262.FunctionCapturedThis
