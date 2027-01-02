import FlowResizeExhaustedPath

/-! After closure compute every later result by exactly one fresh
allocation. Neither capacity changes nor view observations can revive
a source, even when a resize would bring that source back in bounds. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeExhausted
open TypedRABExhausted (iteratorId Command Pair)
open IteratorResize (layout)
open IteratorIndexed (Level base)
open Objects.Iteration
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {p : TypedRABExhausted.Program} {le done : Bool} {b t : Block}
  {w z : Level} {i j n : Nat} {v : Values.Datum} {q : Pair} {xs ys : List Command}

def Terminal : Level → List Command → Level → Prop
  | w,[],z => w = z
  | w,.resize _::tail,z | w,.check _::tail,z => Terminal w tail z
  | w,.next done v::tail,z =>
    done = true ∧ v = .undef ∧ Terminal (Indexed.finish layout w).2 tail z

theorem terminal (h : Path p le b w xs t z) (closed : w.cursor.source = none) :
    Terminal w xs z := by
  induction xs generalizing b w with
  | nil => exact (Prod.mk.inj (Flow.Linear.Route.nil.mp h)).2
  | cons c xs ih =>
    obtain ⟨a,step,tail⟩ := Flow.Linear.Route.cons.mp h
    change Step p le (b,w) c a at step
    cases step with
    | resize => exact ih tail closed
    | check => exact ih tail closed
    | next ok =>
      obtain ⟨status,value,now,_⟩ := sticky ok closed
      refine ⟨status,value,?_⟩
      rw [(finished closed).mp ok.advance]
      exact ih tail now

theorem after_done (first : Reply p le b w true v i z)
    {last : Level} (rest : Path p le b z xs t last) : Terminal z xs last :=
  terminal rest (reply_iff.mp first).closed

theorem terminal_unique {u : Level}
    (a : Terminal w xs z) (b : Terminal w xs u) : z = u := by
  induction xs generalizing w with
  | nil => exact (show w = z from a).symm.trans b
  | cons c xs ih =>
    cases c with
    | resize | check => exact ih a b
    | next => exact ih a.2.2 b.2.2

end JsProof.Test262.ResizeExhausted
