import JPreservationBridgeTriedMirror

/-!
Every accepted program leaves an explicit non-undefined scalar in
the ES5 loop slot. The modern interpreter produces undefined before
we inspect the assertion. Both calls use the same nested source.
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

structure Pairing (cfg : Input) (strict : Bool) (base : St)
    (w : World) (a : Assertion) (obs : Observation) (t : World) (p : Program)
    (src : E .t_string) (file : Prog) (post : St) (out : Out) : Prop where
  text : Shared strict a.text p
  selected : select strict a = some p
  input : src.val = units a.text
  before : Ready strict base w
  modern : Modern strict w a obs t p
  legacy : Receipt cfg strict base p src file post out
  writes : Change base p post strict (presentAt strict w p)
  after : Ready strict post t
  classified : allAgreement strict a = some false
  agreement : (out.val.atN 1).atN 1 = scalar a.expected ↔ false = true

theorem step_pair (bridge : Projects (Execution.Derives cfg))
    (initial : Ready strict base w)
    (step : Completions.Step (driver false) strict w a obs t)
    (selects : select strict a = some p)
    (hint : parseEntry cfg (units a.text) (flag strict) = some (some (Series.top strict p.code))) :
    ∃ src file post out, Pairing cfg strict base w a obs t p src file post out := by
  obtain ⟨direct,read,ok⟩ := selected selects
  have same := decoded read
  have actual := modern_step step same direct
  obtain ⟨_,scan,_⟩ := decoded read
  let src : E .t_string := ⟨units a.text,.utf16 a.text (Direct.valid_text scan)⟩
  obtain ⟨file,st,post,work,edits,after⟩ := initial.step actual ok bridge
  obtain ⟨out,receipt⟩ := work.call (src := src) (Global.text_clean _) hint
  refine ⟨src,file,post,out,same,selects,rfl,initial,actual,receipt,edits,after,?_,?_⟩
  · rw [allAgreement,selects]; rfl
  · rw [receipt.result]
    change scalar p.prior.value = scalar a.expected ↔ _
    rw [same_scalar,← actual.expected]
    exact ⟨fun h => (p.agreement h).elim,fun h => nomatch h⟩

theorem Pairing.later (h : Pairing cfg strict base w a obs t p src file post out) :
    Later base.val post.val := by
  obtain ⟨_,work⟩ := h.legacy.work
  obtain ⟨_,_,_,_,_,_,_,entry,done⟩ := work.steps
  exact (entry.layout.growth.trans entry.plan.install.frame).trans done.plan.asBlock.effect.frame

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
