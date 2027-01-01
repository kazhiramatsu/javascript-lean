import JPreservationBridgeCountdownCall

/-!
With a strict caller, declaration instantiation has one fresh cell.
Only that environment changes. All caller objects and pre-existing
environment records survive the three writes.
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

theorem Program.isolated (p : Program) (bridge : Projects (Execution.Derives cfg))
    (fresh : FreshEval base (Global.entry true) n) :
    ∃ file st post, Work cfg true base p file st post ∧ Change base p post true false := by
  have original := p.original bridge
  let file := original.script true
  have bound : file.val = Series.top true p.raw := original.spelling true
  obtain ⟨st,entered⟩ := fresh.bind (cfg := cfg) (p.declared bridge bound)
    (by intro k member; have eq := List.mem_singleton.mp member; exact eq.symm ▸ p.named)
  have cell := entered.declared (k := p.key) (.head _)
  have mode := Local.root_mode true
  have access := Numeric.private_access (key := p.label) cfg true
    (fresh.inherits.2.trans mode) fresh.lexical
  obtain ⟨start,mid,post,counter,frame,_,_,zero⟩ :=
    access.count (st := st) bridge ⟨entered.context,_,cell⟩
  have plan := p.script bridge counter
  have later := (fresh.layout.growth.trans entered.action.install.frame).trans plan.asBlock.effect.frame
  have alloc : Allocation st.val (n+1) := by
    rw [entered.image]
    exact (Local.initialized_image fresh.alloc [p.key]).1
  have next : FreshEval post (Global.entry true) (n+1) :=
    ⟨counter.last.final,fresh.context.later later,frame.allocation alloc⟩
  refine ⟨file,st,post,
    ⟨bound,bound.symm ▸ original.syntax true,p.annotated original bound,
      _,_,_,_,_,_,entered.entry mode rfl,counter,plan⟩,
    .isolated fresh next (frame.objects.trans entered.untouched.1) ?_ zero⟩
  intro q live
  have ne : q ≠ index n := fun eq => fresh.alloc.future_env (Nat.le_refl _) (eq ▸ live)
  exact (frame.others q ne).trans (entered.untouched.2 q live)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
