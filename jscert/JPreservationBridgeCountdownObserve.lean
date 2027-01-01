import JPreservationBridgeCountdownInput
import JPreservationBridgeCountdownModern
import JPreservationBridgeCountdownCall

/-!
Observe the modern call at the caller's actual state. In particular the
published environment depends on strictness even though the numerical
end state and the body's completion are the same.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}

open Total.Heap
open Local (Parsed FreshEval strictRoot inEval)
open Comparison.Mutable (request)
open Property (Table Frame Current root caller readOwn admits admitted)
variable {base start : St} {src : E .t_string} {file : Prog} {out : Out} {p : Program}
  {item : Objects.Value} {n : Nat} {hit : Bool}

variable {w t : World} {obs : Observation}

structure Modern (strict : Bool) (w : World) (a : Assertion) (obs : Observation) (t : World)
    (p : Program) : Prop where
  executed : Completions.Step (driver false) strict w a obs t
  raw : obs.raw = returned p.modern
  actual : obs.actual = p.modern
  expected : p.modern.datum = a.expected.datum
  events : obs.events = p.events (presentAt strict w p)
  published : t = w.leave strict false (p.resultState (w.enter strict false))

theorem modern_step (step : Completions.Step (driver false) strict w a obs t)
    (shared : Shared strict a.text p) (direct : a.sink = .direct) :
    Modern strict w a obs t p := by
  obtain ⟨ts,scan,_,parsed⟩ := shared
  obtain ⟨tokens,script,s,lex,read,run,seen,endState⟩ := step.computation
  have tok := Option.some.inj (lex.symm.trans scan)
  subst tokens
  have same := Option.some.inj (read.symm.trans parsed)
  subst script
  rw [direct] at run endState
  have answer := Option.some.inj (run.symm.trans (p.run (w.enter strict false)))
  obtain ⟨raw,final⟩ := Prod.mk.inj answer
  have eq : obs.actual = p.modern := by rw [step.value,raw]; rfl
  refine ⟨step,raw,eq,?_,?_,?_⟩
  · rw [← eq]; exact step.agrees
  · have events : obs.events = s.log := congrArg Observation.events seen
    rw [events,final,recorded]
  · rw [endState,final]; rfl

theorem Modern.private_globals (h : Modern true w a obs t p) :
    t.globals = w.globals := by rw [h.published]; rfl

theorem Modern.shared_globals (h : Modern false w a obs t p) :
    t.globals = (p.resultState (w.enter false false)).env := by rw [h.published]; rfl

theorem fresh (w : World) (p : Program) : presentAt true w p = false := rfl

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
