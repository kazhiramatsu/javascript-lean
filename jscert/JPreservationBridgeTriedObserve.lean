import JPreservationBridgeTriedInput
import JPreservationBridgeTriedModern
import JPreservationBridgeTriedCall

/-!
Observe the modern call at the caller's actual state. In particular the
published environment depends on strictness even though the numerical
end state and the body's completion are the same.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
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


def presentAt (strict : Bool) (w : World) (p : Program) :=
  if strict then false else (Completions.lookup p.name w.globals).isSome

def inputState (strict : Bool) (w : World) :=
  (w.publish (.named "completion") .undef).enter strict false

def published (strict : Bool) (w : World) (p : Program) :=
  ((w.publish (.named "completion") .undef).leave strict false
    (p.last (inputState strict w))).publish (.named "completion") .undef

structure Modern (strict : Bool) (w : World) (a : Assertion) (obs : Observation) (t : World)
    (p : Program) : Prop where
  executed : Completions.Step (driver false) strict w a obs t
  counter : Completions.Flow.variableName p.name = true
  raw : obs.raw = returned .undef
  actual : obs.actual = .undef
  expected : Scalar.undef.datum = a.expected.datum
  events : obs.events = (p.last (inputState strict w)).log
  result : t = published strict w p

theorem modern_step (step : Completions.Step (driver false) strict w a obs t)
    (shared : Shared strict a.text p) (named : a.sink = .named "completion") :
    Modern strict w a obs t p := by
  have counter := shared.names
  obtain ⟨ts,scan,_,parsed⟩ := shared
  obtain ⟨tokens,script,s,lex,read,run,seen,endState⟩ := step.computation
  have tok := Option.some.inj (lex.symm.trans scan)
  subst tokens
  have same := Option.some.inj (read.symm.trans parsed)
  subst script
  rw [named] at run endState
  have answer := Option.some.inj (run.symm.trans (p.modern (inputState strict w)))
  obtain ⟨raw,final⟩ := Prod.mk.inj answer
  have eq : obs.actual = .undef := by rw [step.value,raw]; rfl
  refine ⟨step,counter,raw,eq,?_,?_,?_⟩
  · rw [← eq]; exact step.agrees
  · have events : obs.events = s.log := congrArg Observation.events seen
    rw [events,final]
  · rw [endState,final,eq]; rfl

theorem counter_differs {name : String} (valid : Completions.Flow.variableName name = true) :
    "completion" ≠ name := by
  intro eq
  subst name
  exact (by decide +kernel : Completions.Flow.variableName "completion" ≠ true) valid

theorem input_globals {name : String} (valid : Completions.Flow.variableName name = true) :
    Completions.lookup name (inputState false w).env = Completions.lookup name w.globals := by
  change Completions.lookup name (("completion",.data .undef) :: w.globals) = _
  rw [Completions.lookup,ite_eq_right (counter_differs valid)]

theorem Modern.shared_globals (h : Modern false w a obs t p) {name : String}
    (valid : Completions.Flow.variableName name = true) :
    Completions.lookup name t.globals =
      Completions.lookup name (p.last (inputState false w)).env := by
  rw [h.result]
  change Completions.lookup name (("completion",.data .undef) :: _) = _
  rw [Completions.lookup,ite_eq_right (counter_differs valid)]
  rfl

theorem Modern.reserved (h : Modern strict w a obs t p) :
    (Completions.lookup p.name (inputState strict w).env).isSome = presentAt strict w p := by
  cases strict
  · exact congrArg Option.isSome (input_globals h.counter)
  · rfl

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
