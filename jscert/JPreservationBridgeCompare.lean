import JPreservationSeriesCaught
import JPreservationBridgeDriver
import JPreservationBridgePrepare

/-!
Both machines run the translated statement list, with independently
constructed witnesses. The Test262 model emits events, rather than
representing the fresh catch object in its store. Only the script
result is compared, preserving the two postconditions separately.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open Sequence (Saved)
open Series (Plan)

variable {cfg : Input} {st : St} {cx : Ctx} {n : Nat}


def Construct.program (p : Construct) (prior : Constant) (strict : Bool) :=
  Series.top strict [Series.evaluate prior.term,p.raw]

def Construct.initialPost (p : Construct) := p.store F.state_initial_0.val 1

theorem Construct.alignment (p : Construct) (bridge : Projects (Execution.Derives cfg))
    (prior : Constant) (strict : Bool) :
    Series.Alignment strict [Series.evaluate prior.term,p.raw]
      [Series.evaluate prior.term,p.code] := by
  obtain ⟨src,typed⟩ := p.input_code (st := F.state_initial_0) (cx := Global.entry strict)
    bridge initial_typed_state (Global.entry_context strict) Series.at_start
  exact ((Series.Alignment.nil strict).eval prior.literal).push src typed
    (p.info strict).1 (p.info strict).2

theorem Construct.legacy_iff (p : Construct) (bridge : Projects (Execution.Derives cfg))
    {prior : Constant} {file : Prog} {strict : Bool} {o : Out}
    (same : file.val = p.program prior strict) :
    Execution.Derives cfg (.javascript file o) ↔
      o.val = normalOut p.initialPost (scalar (p.legacy prior)) := by
  have aligned := p.alignment bridge prior strict
  have eq : file = aligned.script := Subtype.ext
    (same.trans (aligned.entries.spelling strict).symm)
  rw [eq]
  have plan := p.plan (st := F.state_initial_0) (cx := Global.entry strict)
    bridge initial_typed_state (Global.entry_context strict) Series.at_start prior
  exact plan.script_iff aligned.ready

structure LegacyRun (cfg : Input) (p : Construct) (prior : Constant) (strict : Bool)
    (file : Prog) (o : Out) : Prop where
  same : file.val = p.program prior strict
  executed : Execution.Derives cfg (.javascript file o)
  certified : Certified (.javascript file o) F.state_initial_0.val (Global.entry strict).val
      p.initialPost (result "normal" (scalar (p.legacy prior)))
  unique : ∀ alt, Execution.Derives cfg (.javascript file alt) → alt = o

theorem Construct.legacy_run (p : Construct) (bridge : Projects (Execution.Derives cfg))
    (prior : Constant) (strict : Bool) :
    ∃ file o, LegacyRun cfg p prior strict file o := by
  have aligned := p.alignment bridge prior strict
  have plan := p.plan (st := F.state_initial_0) (cx := Global.entry strict)
    bridge initial_typed_state (Global.entry_context strict) Series.at_start prior
  obtain ⟨o,run,cert,uniq⟩ := plan.script_unique aligned.ready
  exact ⟨aligned.script,o,aligned.entries.spelling strict,run,cert,uniq⟩

theorem Construct.modern_result (p : Construct) (prior : Constant)
    {depth rounds : Nat} {s t : Completions.State} {c : Completions.Completion}
    (run : (p.flow prior).run depth rounds s = some (c,t)) :
    c = Completions.returned p.modern ∧ t = p.after s := by
  have more := (p.flow prior).grows (Nat.le_max_left depth 4) (Nat.le_max_left rounds 1) _ _ _ run
  have lock := p.driver prior s (Nat.le_max_right depth 4) (Nat.le_max_right rounds 1)
  exact Prod.mk.inj (Option.some.inj (more.symm.trans lock))

theorem Construct.payload_iff (p : Construct) (prior : Constant) :
    (p.legacy prior).datum = p.modern.datum ↔ p.payload.isSome = true := by
  unfold legacy modern
  cases p.payload with
  | none => exact ⟨fun bad => (prior.defined bad).elim,fun bad => by cases bad⟩
  | some _ => exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem Construct.compare (p : Construct) (bridge : Projects (Execution.Derives cfg))
    {prior : Constant} {strict : Bool} {file : Prog} {o : Out}
    {depth rounds : Nat} {s t : Completions.State} {c : Completions.Completion}
    (same : file.val = p.program prior strict)
    (old : Execution.Derives cfg (.javascript file o))
    (current : (p.flow prior).run depth rounds s = some (c,t)) :
    t = p.after s ∧ o.val.atN 0 = p.initialPost ∧
      (observe (o.val.atN 1) = scalar c.asValue ↔ p.payload.isSome = true) := by
  obtain ⟨rfl,after⟩ := p.modern_result prior current
  rw [(p.legacy_iff bridge same).mp old]
  exact ⟨after,rfl,(same_scalar _ _).trans (p.payload_iff prior)⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison
