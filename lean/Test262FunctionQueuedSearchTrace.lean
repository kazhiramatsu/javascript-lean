import Test262FunctionQueuedSearchWalk

/-! Every execution creates a single queued callback and delivers the shortened query to the second search. The two listeners carry the same tag array but distinct query activations. No call to the second listener is scheduled. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionQueuedSearch
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open FunctionHeritage (take tight startOf assertion Picked Written project put)

def Trace (expose : Bool) (q : Text) (pos : Nat) :=
  Written starting timer (key "prototype") prototypeId replacement ∧
  Written replacement timer (key "q") queue ready ∧
  Posted ready expose q 14 ∧ Scheduled expose q ∧ Pending expose q ∧
  (∀ strict, Captured strict q pos ∧ Walked strict expose q pos) ∧
  Posted (waiting expose q) expose (tail q pos) 19 ∧
  Picked (finalState expose q pos) globalId (key "later") 19 ∧
  14 ≠ (19 : Nat)

theorem trace (expose q pos) : Trace expose q pos :=
  ⟨writes.1,writes.2,first_post expose q,scheduled expose q,pending expose q,
    fun strict => ⟨captured strict q pos,walked strict expose q pos⟩,
    second_post expose q pos,get_iff.mpr rfl,by decide⟩

structure Program where
  actual : Text
  expected : Text
  query : Text
  pos : Nat
  additional : Option Text
  deriving Lean.ToExpr

def matchesQuery (q : Text) (pos : Nat) : Option Text → Bool
  | none => true
  | some want => decide (tail q pos = want)

def check (p : Program) :=
  decide (p.actual = p.expected) && matchesQuery p.query p.pos p.additional

def Extra (q : Text) (pos : Nat) : Option Text → Prop
  | none => True
  | some want =>
    let h := finalState true q pos
    Get FunctionSurface.call h 19 (key "query") (.object 19) 4 (.normal (boxed want),h)

def Verified (p : Program) :=
  Trace p.additional.isSome p.query p.pos ∧ p.actual = p.expected ∧
  Extra p.query p.pos p.additional

theorem extra {q pos want} (ok : matchesQuery q pos want = true) : Extra q pos want := by
  cases want with
  | none => exact True.intro
  | some text =>
    have eq : tail q pos = text := of_decide_eq_true ok
    subst text
    exact (next_result q pos).2

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨trace _ _ _,of_decide_eq_true a,extra b⟩

end JsProof.Test262.FunctionQueuedSearch
