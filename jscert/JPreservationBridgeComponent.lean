import JPreservationBridgePostTrace

/-!
Shared interface for a statement fragment that terminates normally
without changing the ES5 store. A preceding list may contain any
number of literal statements. Its last value can be exposed exactly
when the ES5 statement completed with an empty slot.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Statements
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

structure Component where
  spelling : List Lexeme
  trailingSemi : Bool
  statement : Statement
  raw : T
  code : T
  old : Option Scalar
  modern : Scalar
  log : List Event

def Component.program (p : Component) (xs : Arm) (strict : Bool) :=
  Series.top strict (terms xs ++ [p.raw])

def Component.items (p : Component) (xs : Arm) := values xs ++ [p.statement]

def Component.flow (p : Component) (xs : Arm) : Completions.Flow.Script :=
  ⟨[],.none,.block (p.items xs)⟩

def Component.prior (p : Component) (xs : Arm) := p.old.or (output xs)

def Component.agrees (p : Component) (xs : Arm) :=
  decide (((p.prior xs).getD .undef).datum = p.modern.datum)

structure Law (cfg : Input) (p : Component) : Prop where
  source : Source .t_stat p.raw
  typed : Has .t_stat p.raw
  prepared : ∀ strict, annotate (flag strict) [] p.raw = p.code ∧ collectVars p.code = []
  effect : ∀ {st : St} {cx : Ctx}, StateOK st.val → Context st.val cx.val →
    Effect cfg st.val cx.val p.code st.val (result "normal" (slot p.old))
  run : ∀ s, evaluate 8 23 p.statement s = some (returned p.modern,Posted.logging s p.log)

variable {p : Component} {strict : Bool} {xs : Arm}

theorem Law.alignment (h : Law cfg p) (xs : Arm) (strict : Bool) :
    Series.Alignment strict (terms xs ++ [p.raw]) (terms xs ++ [p.code]) :=
  (Posted.prior_alignment _ strict).push h.source h.typed
    (h.prepared strict).1 (h.prepared strict).2

theorem Law.plan (h : Law cfg p) (bridge : Projects (Execution.Derives cfg)) (xs : Arm)
    (hs : StateOK st.val) (hc : Context st.val cx.val) :
    Plan cfg st cx (terms xs ++ [p.code]) st.val (result "normal" (slot (p.prior xs))) := by
  have front := arm_plan (st := st) (cx := cx) bridge hs hc xs
  have body := h.effect (st := st) (cx := cx) hs hc
  have all := front.next (saved xs _) body
  rw [show result "normal" (slot (p.prior xs)) = Sequence.fill (slot (output xs))
    (result "normal" (slot p.old)) from (Posted.fill_result .normal (output xs) p.old).symm]
  exact all

theorem Law.legacy_iff (h : Law cfg p) (bridge : Projects (Execution.Derives cfg))
    {file : Prog} {o : Out} (same : file.val = p.program xs strict) :
    Execution.Derives cfg (.javascript file o) ↔
      o.val = normalOut F.state_initial_0.val (slot (p.prior xs)) := by
  have aligned := h.alignment xs strict
  have eq : file = aligned.script := Subtype.ext
    (same.trans (aligned.entries.spelling strict).symm)
  rw [eq]
  have plan := h.plan (st := F.state_initial_0) (cx := Global.entry strict)
    bridge xs initial_typed_state (Global.entry_context strict)
  exact plan.script_iff aligned.ready

structure Legacy (cfg : Input) (p : Component) (xs : Arm) (strict : Bool)
    (file : Prog) (o : Out) : Prop where
  same : file.val = p.program xs strict
  executed : Execution.Derives cfg (.javascript file o)
  certified : Certified (.javascript file o) F.state_initial_0.val (Global.entry strict).val
      F.state_initial_0.val (result "normal" (slot (p.prior xs)))
  unique : ∀ alt, Execution.Derives cfg (.javascript file alt) → alt = o

theorem Law.legacy_run (h : Law cfg p) (bridge : Projects (Execution.Derives cfg))
    (xs : Arm) (strict : Bool) : ∃ file o, Legacy cfg p xs strict file o := by
  have aligned := h.alignment xs strict
  have plan := h.plan (st := F.state_initial_0) (cx := Global.entry strict)
    bridge xs initial_typed_state (Global.entry_context strict)
  obtain ⟨o,run,cert,uniq⟩ := plan.script_unique aligned.ready
  exact ⟨aligned.script,o,aligned.entries.spelling strict,run,cert,uniq⟩

theorem Law.runs (h : Law cfg p) (xs : Arm) (s : Completions.State) :
    (p.flow xs).run 24 8 s = some (returned p.modern,Posted.logging s p.log) := by
  have last : Listed (evaluate 8 23) [p.statement] s
      (returned p.modern) (Posted.logging s p.log) := by
    rw [← Completions.append_empty (returned _)]
    exact .step (h.run s) rfl .done
  have first := (block_list xs s).refine
    (Completions.Flow.evaluation_grows (by decide : 1 ≤ 23) (by decide : 1 ≤ 8))
  exact Completions.Flow.script_iff.mpr ⟨s,s,rfl,rfl,(Completions.Flow.appended first rfl last).replay⟩

theorem Law.compare (h : Law cfg p) (bridge : Projects (Execution.Derives cfg))
    {file : Prog} {o : Out} {d r : Nat} {s u : Completions.State} {c : Completions.Completion}
    (same : file.val = p.program xs strict) (old : Execution.Derives cfg (.javascript file o))
    (current : (p.flow xs).run d r s = some (c,u)) :
    u = Posted.logging s p.log ∧ o.val.atN 0 = F.state_initial_0.val ∧
      (observe (o.val.atN 1) = scalar c.asValue ↔ p.agrees xs = true) := by
  have more := (p.flow xs).grows (Nat.le_max_left d 24) (Nat.le_max_left r 8) _ _ _ current
  have lock := (p.flow xs).grows (Nat.le_max_right d 24) (Nat.le_max_right r 8) _ _ _ (h.runs xs s)
  obtain ⟨rfl,after⟩ := Prod.mk.inj (Option.some.inj (more.symm.trans lock))
  rw [(h.legacy_iff bridge same).mp old]
  refine ⟨after,rfl,?_⟩
  change observe (encode ⟨.normal,p.prior xs⟩) = scalar p.modern ↔ _
  rw [observed,same_scalar,Component.agrees,decide_eq_true_iff]
  rfl

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Statements
