import JPreservationBridgeMutableWork

/-!
An executable eval request, including the parser-table entry. Every
solution at this request must return precisely the post-state and
completion obtained by executing the annotated program. The same
caller can be used for subsequent requests at the next fresh address.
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

variable {root : FreshEval base caller n}

def request (base : St) (caller : Ctx) (src : E .t_string) (out : Out) :=
  Judgment.expr base caller (callEval (singleArg src)) out

structure Receipt (cfg : Input) (p : Counter) (root : FreshEval base caller n)
    (src : E .t_string) (file : Prog) (post : St) (out : Out) : Prop where
  strictMode : caller.val.atN 3 = flag true
  parsed : Parsed cfg caller true src (Global.prepare file)
  work : ∃ start mid, Work cfg p root file start mid post
  executed : Execution.Derives cfg (request base caller src out)
  result : out.val = normalOut post.val (scalar p.old)
  exact : ∀ alt, Execution.Derives cfg (request base caller src alt) ↔
    alt.val = normalOut post.val (scalar p.old)

theorem Work.later (work : Work cfg p root file st mid post) : Later base.val post.val :=
  (root.layout.growth.trans work.entered.action.install.frame).trans work.flips.frame

theorem Receipt.restart (receipt : Receipt cfg p root src file post out) :
    FreshEval post caller (n+1) := by
  obtain ⟨_,_,work⟩ := receipt.work
  exact ⟨work.flips.final,root.context.later work.later,work.frame.2.2⟩

theorem Work.receipt (work : Work cfg p root file st mid post)
    (mode : caller.val.atN 3 = flag true) (valid : src.val.ok = true)
    (hint : parseEntry cfg src.val (flag true) = some (some (Series.top true p.code))) :
    ∃ out, Receipt cfg p root src file post out := by
  have entry := work.entered.entry mode rfl
  have parsed := entry.parsed (src := src) valid (by rw [work.annotated]; exact hint)
  have h := work.completed.asBlock.effect
  have exit := Direct.scalar_exit (old := some p.old) h.final h.result
  obtain ⟨o,run,seen⟩ := entry.call_exists parsed work.annotated work.completed exit
  exact ⟨o,mode,parsed,⟨_,_,work⟩,run,seen,
    fun _ => entry.call_iff parsed work.annotated work.completed exit⟩

theorem Counter.call (p : Counter) (root : FreshEval base caller n)
    (mode : caller.val.atN 3 = flag true) (valid : src.val.ok = true)
    (bridge : Projects (Execution.Derives cfg))
    (hint : parseEntry cfg src.val (flag true) = some (some (Series.top true p.code))) :
    ∃ file post out, Receipt cfg p root src file post out := by
  obtain ⟨file,st,mid,post,work⟩ := p.prepare root mode bridge
  obtain ⟨out,receipt⟩ := work.receipt mode valid hint
  exact ⟨file,post,out,receipt⟩

theorem Counter.configured (p : Counter) (root : FreshEval base caller n)
    (mode : caller.val.atN 3 = flag true) (valid : src.val.ok = true)
    (bridge : Projects (Execution.Derives (configure cfg src.val true p.code))) :
    ∃ file post out, Receipt (configure cfg src.val true p.code) p root src file post out := by
  apply p.call root mode valid bridge
  have entries : Series.Entries p.code := p.entries bridge (labs := plain) Loop.plain_source
  have parsed := Local.first_entry src true (entries.script true) cfg
  change parseEntry
      ⟨(src.val,flag true,some (entries.script true).val) :: cfg.parses⟩
      src.val (flag true) = some (some (entries.script true).val) at parsed
  rw [entries.spelling] at parsed
  exact parsed

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
