import JModelYieldCommandTrace

/-!
A permission on iterator accesses is necessary and sufficient exactly on the queries recorded in a completed execution. The ordinary partial-visit rules still apply to earlier failures.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Delegation
open Test262
open YieldDelegate (Query Response Event Phase Host Receipt)
open Flow (Runs Visits)

open YieldDelegate (Memory Instruction Entry Step Command Ran)

def queries : Entry → List Query
  | .same .. => []
  | .request _ obs => obs.queries.map Event.query

abbrev Reaches := @Reached Memory (List Entry) YieldDelegate.host

variable {s u : Memory} {xs : List Entry} {cs : List Command} {i : Instruction} {q : Query}

theorem at_instruction (h : Step s i (xs,u)) :
    Reaches (instruction i) s q ↔ q ∈ xs.flatMap queries := by
  cases h with
  | basic =>
    rw [instruction]
    exact ⟨fun r => (local_quiet r).elim,fun e => (by cases e)⟩
  | same =>
    rw [instruction]
    exact ⟨fun r => (local_quiet r).elim,fun e => (by cases e)⟩
  | request req _ =>
    rw [instruction,Reaches,bind (request_iff.mpr req)]
    rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,queries,← requested req]
    exact ⟨fun h => h.elim id (fun r => (local_quiet r).elim),.inl⟩

theorem recorded (ok : Runs sys (series cs) s xs u) :
    Reaches (series cs) s q ↔ q ∈ xs.flatMap queries := by
  induction cs generalizing s xs with
  | nil =>
    rw [series] at ok
    cases ok
    exact ⟨fun ⟨_,v⟩ => (by cases v),fun e => (by cases e)⟩
  | cons c cs ih =>
    obtain ⟨_,_,_,step,more,rfl⟩ := cons.mp ok
    rw [series,Reaches,bind (action_iff.mpr step),List.flatMap_append,List.mem_append]
    exact or_congr (at_instruction step) (mapped.trans (ih more))

def policy (allowed : Query → Prop) : Flow.System Memory Query Response :=
  ⟨expand YieldDelegate.host,fun q _ => allowed q⟩

theorem policy_iff {allowed : Query → Prop} :
    Runs (policy allowed) (series cs) s xs u ↔
      Ran s cs (xs,u) ∧ ∀ q ∈ xs.flatMap queries, allowed q := by
  rw [Runs.policy_iff]
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨run_iff.mp ok,fun q mem => ?_⟩
    obtain ⟨v,atQ⟩ := (recorded ok).mpr mem
    exact h q v atQ
  · rintro ⟨h,allow⟩
    have ok := run_iff.mpr h
    exact ⟨ok,fun q v atQ => allow q ((recorded ok).mp ⟨v,atQ⟩)⟩

end JsProof.JSCert.Registered.Delegation
