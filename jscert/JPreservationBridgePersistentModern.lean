import JPreservationBridgePersistentWork
import JPreservationBridgeMutableModern
import JPreservationBridgeMutableRead

/-!
The Test262 environment survives between non-strict direct eval calls.
A declaration reserves storage on the first call only. Subsequent same
name calls still have a write event, even if the new value is unchanged.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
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
open Local (Parsed)
open Comparison.Mutable (Counter request)
open Property (Table Frame Current root caller readOwn admits admitted)
variable {base : St} {src : E .t_string} {file : Prog} {out : Out} {p : Counter}
  {item : Objects.Value} {word : Values.Text}

variable {w t : World} {obs : Observation} {hit : Bool}

def presentAt (w : World) (p : Counter) :=
  (Completions.lookup p.name w.globals).isSome

def eventsAt (p : Counter) (hit : Bool) : List Event :=
  (if hit then [] else [.reserve p.name (.data .undef)]) ++
    [.write p.name (.data (.bool p.enter))] ++
    (if p.enter then [.test true,.write p.name (.data (.bool false))] else []) ++ [.test false]

theorem recorded (p : Counter) (w : World) :
    (p.resultState (w.enter false false)).log = eventsAt p (presentAt w p) := by
  change (p.resultState ⟨w.globals,w.serial,[]⟩).log = _
  unfold Mutable.Counter.resultState Mutable.Counter.last Mutable.Counter.first Mutable.Counter.ready
    eventsAt presentAt
  cases e : Completions.lookup p.name w.globals <;> split <;> rfl

theorem installed (p : Counter) (s : Completions.State) :
    Completions.lookup p.name (p.resultState s).env = some (.data (.bool false)) := by
  have read := p.final_read s
  rw [Completions.State.read] at read
  split at read
  next v found => cases read; exact found
  next => cases read

structure Modern (w : World) (a : Assertion) (obs : Observation) (t : World)
    (p : Counter) : Prop where
  executed : Completions.Step (driver false) false w a obs t
  raw : obs.raw = returned p.modern
  actual : obs.actual = p.modern
  expected : p.modern.datum = a.expected.datum
  events : obs.events = eventsAt p (presentAt w p)
  globals : t.globals = (p.resultState (w.enter false false)).env

theorem modern_step (step : Completions.Step (driver false) false w a obs t)
    (shared : Comparison.Mutable.Shared false a.text p) (direct : a.sink = .direct) :
    Modern w a obs t p := by
  obtain ⟨ts,scan,_,parsed⟩ := shared
  obtain ⟨tokens,script,s,lex,read,run,seen,endState⟩ := step.computation
  have tok := Option.some.inj (lex.symm.trans scan)
  subst tokens
  have same := Option.some.inj (read.symm.trans parsed)
  subst script
  rw [direct] at run endState
  have answer := Option.some.inj (run.symm.trans (p.run (w.enter false false)))
  obtain ⟨raw,final⟩ := Prod.mk.inj answer
  have eq : obs.actual = p.modern := by rw [step.value,raw]; rfl
  refine ⟨step,raw,eq,?_,?_,?_⟩
  · rw [← eq]; exact step.agrees
  · have events : obs.events = s.log := congrArg Observation.events seen
    rw [events,final,recorded]
  · rw [endState,final]; rfl

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
