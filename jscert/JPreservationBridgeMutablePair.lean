import JPreservationBridgeMutableInput
import JPreservationBridgeMutableModern
import JPreservationBridgeMutableReceipt

/-!
At each direct strict assertion, bind the exact UTF-16 eval input to
both evaluations. Compare the normal completion, log and final value of
the declared binding. The ES5 result is the previous value precisely
when the modern loop supplied undefined instead.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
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
open Local (Parsed FreshEval strictRoot inEval singleArg callEval configure)
variable {base : St} {caller : Ctx} {n : Nat} {src : E .t_string} {file : Prog}
  {out : Out} {p : Counter}

variable {w t : World} {obs : Observation} {root : FreshEval base caller n}

structure Modern (w : World) (a : Assertion) (obs : Observation) (t : World)
    (p : Counter) : Prop where
  executed : Completions.Step (driver false) true w a obs t
  raw : obs.raw = returned p.modern
  actual : obs.actual = p.modern
  expected : p.modern.datum = a.expected.datum
  events : obs.events = p.events
  result : (p.resultState (w.enter true false)).read p.name = some (.bool false)
  outside : t.globals = w.globals

theorem modern_step (step : Completions.Step (driver false) true w a obs t)
    (shared : Shared true a.text p) (direct : a.sink = .direct) :
    Modern w a obs t p := by
  obtain ⟨ts,scan,_,parsed⟩ := shared
  obtain ⟨tokens,script,s,lex,read,run,seen,_⟩ := step.computation
  have tok := Option.some.inj (lex.symm.trans scan)
  subst tokens
  have same := Option.some.inj (read.symm.trans parsed)
  subst script
  rw [direct] at run
  have answer := Option.some.inj (run.symm.trans (p.run (w.enter true false)))
  obtain ⟨raw,final⟩ := Prod.mk.inj answer
  have eq : obs.actual = p.modern := by rw [step.value,raw]; rfl
  refine ⟨step,raw,eq,?_,?_,p.final_read _,step.strict_frame direct⟩
  · rw [← eq]; exact step.agrees
  · have events : obs.events = s.log := congrArg Observation.events seen
    rw [events,final,p.log]

structure Pairing (cfg : Input) (root : FreshEval base caller n)
    (w : World) (a : Assertion) (obs : Observation) (t : World) (p : Counter)
    (src : E .t_string) (file : Prog) (post : St) (out : Out) : Prop where
  text : Shared true a.text p
  selected : select true a = some p
  input : src.val = units a.text
  modern : Modern w a obs t p
  legacy : Receipt cfg p root src file post out
  classified : allAgreement true a = some p.finish.value.isSome
  agreement : (out.val.atN 1).atN 1 = scalar a.expected ↔ p.finish.value.isSome = true

theorem step_pair (bridge : Projects (Execution.Derives cfg))
    (root : FreshEval base caller n) (mode : caller.val.atN 3 = flag true)
    (step : Completions.Step (driver false) true w a obs t)
    (selects : select true a = some p)
    (hint : parseEntry cfg (units a.text) (flag true) = some (some (Series.top true p.code))) :
    ∃ src file post out, Pairing cfg root w a obs t p src file post out := by
  obtain ⟨_,direct,read⟩ := selected selects
  have same := decoded read
  have actual := modern_step step same direct
  obtain ⟨_,scan,_⟩ := decoded read
  let src : E .t_string := ⟨units a.text,.utf16 a.text (Direct.valid_text scan)⟩
  obtain ⟨file,post,out,receipt⟩ :=
    p.call (src := src) root mode (Global.text_clean _) bridge hint
  refine ⟨src,file,post,out,same,selects,rfl,actual,receipt,?_,?_⟩
  · rw [allAgreement,selects]; rfl
  · rw [receipt.result]
    change scalar p.old = scalar a.expected ↔ _
    rw [same_scalar,← actual.expected]
    exact p.agreement

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
