import Test262RegExpOutputText

/-! A result initialized from array index zero can be read repeatedly
without changing the projected Script global or the heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpOutput
open Objects
open Values (Text)
open RegExpFault (Input)
open RegExpSweep (declare start vacant Declared Written Read)
open PrimitiveHome (key)
open RegExpTemplate (text)
open StringScripts (getter)

structure Projection where
  prior : Prior
  slot : String
  source : Input
  arg : Option Text
  tests : List Comparison
  deriving Lean.ToExpr

def Projection.run (q : Projection) : Option Bool := do
  let e ← declare [key q.slot] start
  if vacant e (key q.slot) then
    let (x,h) ← build q.prior q.source
    let (i,u) ← result x h q.arg
    let (s,_) ← first u i
    return q.tests.all (fun c => c.check s)
  else none

def Projection.Correct (q : Projection) :=
  ∃ e x h i u s t z, Declared [key q.slot] start e ∧ Built q.prior q.source x h ∧
    Invoked x h q.arg (.normal (some i),u) ∧
    Get getter u i RegExpExec.zeroKey (.object i) 3 (.normal (text s),t) ∧
    Written e (key q.slot) (text s) z ∧
    (∀ c ∈ q.tests, Read z (key q.slot) (text s) ∧ c.holds s)

theorem comparisons {cs : List Comparison} (ok : cs.all (fun c => c.check s) = true) :
    ∀ c ∈ cs, c.holds s := by
  induction cs with
  | nil => intro _ h;cases h
  | cons c cs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro x h
    cases h with
    | head => exact comparison_iff.mp first
    | tail _ mem => exact ih rest _ mem

theorem projection (ok : Projection.run q = some true) : q.Correct := by
  obtain ⟨e,decl,more⟩ := Assign.bind_some_iff.mp ok
  dsimp only at more
  split at more
  next empty =>
    obtain ⟨⟨x,h⟩,made,rest⟩ := Assign.bind_some_iff.mp more
    obtain ⟨⟨i,u⟩,hit,endCall⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨s,t⟩,value,last⟩ := Assign.bind_some_iff.mp endCall
    obtain ⟨write,stored⟩ := (RegExpSweep.vacant_bound empty).write (text s)
    exact ⟨e,x,h,i,u,s,t,_,RegExpSweep.declared decl,built made,returned hit,element value,
      write,fun c mem => ⟨stored.read,comparisons (cs := q.tests) (s := s)
        (Option.some.inj last) c mem⟩⟩
  next => cases more

end JsProof.Test262.RegExpOutput
