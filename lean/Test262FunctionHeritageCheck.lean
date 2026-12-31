import Test262FunctionHeritageReport

/-! The assignments, constructors, argument reference and membership observation are witnessed on consecutive states. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionHeritage
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)

structure Program where
  rewire : Bool
  target : Which
  expected : Bool
  deriving Lean.ToExpr

def run (p : Program) : Option Bool := do
  let h ← assignFn start .base
  let t ← assignFn h .child
  let s ← link t p.rewire
  let (j,u) ← build s
  report u j p.target

def Verified (p : Program) :=
  ∃ h t s j u, Installed start .base h ∧ Installed h .child t ∧ Linked t p.rewire s ∧
    Built s j u ∧ Reported u j p.target p.expected

def check (p : Program) := decide (run p = some p.expected)

theorem verified {p} (ok : check p = true) : Verified p := by
  have result : run p = some p.expected := of_decide_eq_true ok
  unfold run at result
  obtain ⟨h,a,r⟩ := unpack result
  obtain ⟨t,b,r⟩ := unpack r
  obtain ⟨s,c,r⟩ := unpack r
  obtain ⟨⟨j,u⟩,d,r⟩ := unpack r
  exact ⟨h,t,s,j,u,installed a,installed b,linked c,built d,reported r⟩

end JsProof.Test262.FunctionHeritage
