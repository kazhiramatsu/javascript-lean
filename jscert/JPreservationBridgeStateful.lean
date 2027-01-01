import JPreservationBridgeGrammar

/-!
A component may change the heap of its enclosing script. The input
is a literal prefix followed by a source statement. Its legacy plan
runs the actual statement in the global entry context. Agreement is
compared on observed completion values, keeping the final heap as
a separate, independently checked conclusion.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Stateful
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
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}
open Posted (Jump)
open Statements (Component Grammar)
open JsProof.Test262.Completions.Flow (evaluation_grows)

variable {p : Component} {xs : Arm} {strict : Bool} {post : T}

structure Law (cfg : Input) (strict : Bool) (p : Component) (post : T) : Prop where
  source : Source .t_stat p.raw
  typed : Has .t_stat p.raw
  prepared : annotate (flag strict) [] p.raw = p.code ∧ collectVars p.code = []
  effect : Effect cfg F.state_initial_0.val (Global.entry strict).val p.code post
    (result "normal" (slot p.old))
  run : ∀ s, evaluate 8 23 p.statement s = some (returned p.modern,Posted.logging s p.log)

theorem Law.alignment (h : Law cfg strict p post) (xs : Arm) :
    Series.Alignment strict (terms xs ++ [p.raw]) (terms xs ++ [p.code]) :=
  (Posted.prior_alignment _ strict).push h.source h.typed h.prepared.1 h.prepared.2

theorem Law.plan (h : Law cfg strict p post) (bridge : Projects (Execution.Derives cfg))
    (xs : Arm) : Plan cfg F.state_initial_0 (Global.entry strict) (terms xs ++ [p.code]) post
      (result "normal" (slot (p.prior xs))) := by
  have prior := arm_plan (st := F.state_initial_0) (cx := Global.entry strict) bridge
    initial_typed_state (Global.entry_context strict) xs
  have all := prior.next (saved xs _) h.effect
  rw [show result "normal" (slot (p.prior xs)) = Sequence.fill (slot (output xs))
    (result "normal" (slot p.old)) from (Posted.fill_result .normal (output xs) p.old).symm]
  exact all

structure Legacy (cfg : Input) (strict : Bool) (p : Component) (xs : Arm)
    (post : T) (file : Prog) (o : Out) : Prop where
  same : file.val = p.program xs strict
  executed : Execution.Derives cfg (.javascript file o)
  certified : Certified (.javascript file o) F.state_initial_0.val (Global.entry strict).val
    post (result "normal" (slot (p.prior xs)))
  unique : ∀ alt, Execution.Derives cfg (.javascript file alt) → alt = o

theorem Law.legacy_run (h : Law cfg strict p post) (bridge : Projects (Execution.Derives cfg))
    (xs : Arm) : ∃ file o, Legacy cfg strict p xs post file o := by
  have aligned := h.alignment xs
  obtain ⟨o,run,cert,uniq⟩ := (h.plan bridge xs).script_unique aligned.ready
  exact ⟨aligned.script,o,aligned.entries.spelling strict,run,cert,uniq⟩

theorem Law.legacy_iff (h : Law cfg strict p post) (bridge : Projects (Execution.Derives cfg))
    {file : Prog} {o : Out} (same : file.val = p.program xs strict) :
    Execution.Derives cfg (.javascript file o) ↔ o.val = normalOut post (slot (p.prior xs)) := by
  have aligned := h.alignment xs
  have eq : file = aligned.script := Subtype.ext
    (same.trans (aligned.entries.spelling strict).symm)
  rw [eq]
  exact (h.plan bridge xs).script_iff aligned.ready

theorem Law.runs (h : Law cfg strict p post) (xs : Arm) (s : Completions.State) :
    (p.flow xs).run 24 8 s = some (returned p.modern,Posted.logging s p.log) := by
  have last : Listed (evaluate 8 23) [p.statement] s
      (returned p.modern) (Posted.logging s p.log) := by
    rw [← Completions.append_empty (returned _)]
    exact .step (h.run s) rfl .done
  have first := (block_list xs s).refine
    (Completions.Flow.evaluation_grows (by decide : 1 ≤ 23) (by decide : 1 ≤ 8))
  exact Completions.Flow.script_iff.mpr ⟨s,s,rfl,rfl,(Completions.Flow.appended first rfl last).replay⟩

theorem Law.compare (h : Law cfg strict p post) (bridge : Projects (Execution.Derives cfg))
    {file : Prog} {o : Out} {d r : Nat} {s u : Completions.State} {c : Completions.Completion}
    (same : file.val = p.program xs strict) (old : Execution.Derives cfg (.javascript file o))
    (current : (p.flow xs).run d r s = some (c,u)) :
    u = Posted.logging s p.log ∧ o.val.atN 0 = post ∧
      (observe (o.val.atN 1) = scalar c.asValue ↔ p.agrees xs = true) := by
  have more := (p.flow xs).grows (Nat.le_max_left d 24) (Nat.le_max_left r 8) _ _ _ current
  have lock := (p.flow xs).grows (Nat.le_max_right d 24) (Nat.le_max_right r 8) _ _ _ (h.runs xs s)
  obtain ⟨rfl,after⟩ := Prod.mk.inj (Option.some.inj (more.symm.trans lock))
  rw [(h.legacy_iff bridge same).mp old]
  refine ⟨after,rfl,?_⟩
  change observe (encode ⟨.normal,p.prior xs⟩) = scalar p.modern ↔ _
  rw [observed,same_scalar,Component.agrees,decide_eq_true_iff]
  rfl

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Stateful
