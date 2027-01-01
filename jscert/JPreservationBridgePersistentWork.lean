import JPreservationBridgePersistentStart

/-!
Starting at the actual previous heap, run a declaration, the for loop
and its completion. Every derivation of the eval call returns this state
and value. No distinctness of names or fresh-environment premise is used.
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

structure Work (cfg : Input) (base : St) (p : Counter) (file : Prog)
    (st mid post : St) : Prop where
  raw : file.val = Series.top false p.raw
  source : Source .t_prog file.val
  annotated : (Global.prepare file).val = Series.top false p.code
  binding : ∃ hit old, Binding cfg base p st hit old
  entered : Entered cfg base p file st
  flips : ForLoop.Flip cfg st caller p.label p.enter mid post
  completed : Series.Plan cfg st caller p.code post.val (result "normal" (scalar p.old))
  frame : Frame base post root (field p)
  written : Current post (field p) (.primitive (.flag false))

theorem Available.prepare (h : Available base p) (bridge : Projects (Execution.Derives cfg)) :
    ∃ file st mid post, Work cfg base p file st mid post := by
  have original := p.original bridge
  let file := original.script false
  have bound : file.val = Series.top false p.raw := original.spelling false
  obtain ⟨st,hit,old,binding⟩ := h.bind (cfg := cfg)
  have safe := (admitted.mp h.safe).1
  obtain ⟨mid,post,flip,change,updated⟩ := binding.current.flip (key := p.label) bridge safe rfl p.enter
  exact ⟨file,st,mid,post,bound,bound.symm ▸ original.syntax false,p.annotated original bound,
    ⟨hit,old,binding⟩,binding.enter h.table bridge bound,flip,p.script bridge flip,
    binding.frame.trans change,updated⟩

structure Receipt (cfg : Input) (base : St) (p : Counter)
    (src : E .t_string) (file : Prog) (post : St) (out : Out) : Prop where
  parsed : Parsed cfg caller false src (Global.prepare file)
  work : ∃ st mid, Work cfg base p file st mid post
  executed : Execution.Derives cfg (request base caller src out)
  result : out.val = normalOut post.val (scalar p.old)
  exact : ∀ alt, Execution.Derives cfg (request base caller src alt) ↔
    alt.val = normalOut post.val (scalar p.old)

theorem Available.call (h : Available base p) (valid : src.val.ok = true)
    (bridge : Projects (Execution.Derives cfg))
    (hint : parseEntry cfg src.val (flag false) = some (some (Series.top false p.code))) :
    ∃ file post out, Receipt cfg base p src file post out := by
  obtain ⟨file,st,mid,post,work⟩ := h.prepare bridge
  have entry := work.entered
  have parsed := entry.parsed (src := src) valid (by rw [work.annotated]; exact hint)
  have effect := work.completed.asBlock.effect
  have exit := Direct.scalar_exit (old := some p.old) effect.final effect.result
  obtain ⟨o,run,seen⟩ := entry.call_exists parsed work.annotated work.completed exit
  exact ⟨file,post,o,parsed,⟨st,mid,work⟩,run,seen,
    fun _ => entry.call_iff parsed work.annotated work.completed exit⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
