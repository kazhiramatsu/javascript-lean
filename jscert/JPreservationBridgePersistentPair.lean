import JPreservationBridgePersistentMirror
import JPreservationBridgePersistentInput

/-!
Observation of a concrete ES5 eval call and the Test262 step for the same
text. Test262's reservation event is derived from the probe result of the
ES5 declaration. The post-state relation includes every admitted name.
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

structure Pairing (cfg : Input) (base : St)
    (w : World) (a : Assertion) (obs : Observation) (t : World) (p : Counter)
    (src : E .t_string) (file : Prog) (post : St) (out : Out) : Prop where
  text : Comparison.Mutable.Shared false a.text p
  selected : select false a = some p
  input : src.val = units a.text
  start : Mirror base w
  modern : Modern w a obs t p
  legacy : Receipt cfg base p src file post out
  after : Mirror post t
  log : ∀ {st hit old}, Binding cfg base p st hit old → obs.events = eventsAt p hit
  classified : allAgreement false a = some p.finish.value.isSome
  agreement : (out.val.atN 1).atN 1 = scalar a.expected ↔ p.finish.value.isSome = true

theorem step_pair (bridge : Projects (Execution.Derives cfg))
    (start : Mirror base w)
    (step : Completions.Step (driver false) false w a obs t)
    (selects : select false a = some p)
    (hint : parseEntry cfg (units a.text) (flag false) = some (some (Series.top false p.code))) :
    ∃ src file post out, Pairing cfg base w a obs t p src file post out := by
  obtain ⟨_,direct,read,ok⟩ := selected selects
  have same := Comparison.Mutable.decoded read
  have actual := modern_step step same direct
  obtain ⟨_,scan,_⟩ := Comparison.Mutable.decoded read
  let src : E .t_string := ⟨units a.text,.utf16 a.text (Direct.valid_text scan)⟩
  obtain ⟨file,post,out,receipt⟩ :=
    (start.available ok).call (src := src) (Global.text_clean _) bridge hint
  obtain ⟨_,_,work⟩ := receipt.work
  refine ⟨src,file,post,out,same,selects,rfl,start,actual,receipt,start.after actual work,
    fun initial => start.log ok actual initial,?_,?_⟩
  · rw [allAgreement,selects]; rfl
  · rw [receipt.result]
    change scalar p.old = scalar a.expected ↔ _
    rw [same_scalar,← actual.expected]
    exact p.agreement

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
